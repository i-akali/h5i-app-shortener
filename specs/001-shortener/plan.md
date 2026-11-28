# Implementation Plan: Link shortener

**Branch**: `001-shortener` | **Date**: 2026-11-27 | **Spec**: [spec.md](spec.md)

**Input**: Feature specification from `specs/001-shortener/spec.md`

## Summary

A link shortener with one shared space of slugs. The rules of the spec are
decided by a pure Rust kernel, extracted to Lean with Charon and Aeneas and
proved there. An Axum shell authenticates `POST /rpc` with HMAC bearer tokens,
serves `GET /:slug` as a redirect, and stores the links in PostgreSQL through
`h5i-app-pg`. The design follows the board tutorial: a policy over writes, an
invariant over reachable states, and one lemma per command.

## Technical Context

**Language/Version**: Rust (workspace toolchain), Lean 4 v4.31.0

**Primary Dependencies**: h5i-app (`schema!`, `h5i-app-http`, `h5i-app-pg`),
Axum, Charon and Aeneas at the revisions `h5i app doctor` checks

**Storage**: PostgreSQL, one SERIALIZABLE transaction per command

**Testing**: `cargo test`, `h5i app prove`, `h5i app mutate`

**Target Platform**: Linux server

**Project Type**: web-service

**Performance Goals**: N/A (showcase)

**Constraints**: kernel code stays in the subset Charon and Aeneas translate
(`while` loops with indexes, `match` instead of `?`, `Vec<u8>` for text)

**Scale/Scope**: one tenant, all users share the slugs

## Constitution Check

| Principle | Status |
| --- | --- |
| I. Tutorial first | Pass: `docker compose up -d --wait` and `cargo run` |
| II. Small kernel | Pass: loops and matches only |
| K1. Decisions in the kernel | Pass: `transition` decides; the shell builds `Principal` and the slug seed |
| K2. A theorem per rule | Pass: see Proof Map |
| K3. Proof gate | Pass: `h5i app check` gates every handwritten module |
| K4. A mutant per proof | Pass: one mutant per ID |
| K5. Trust boundary | Pass: boundary and assumption nodes in `h5i-app.ui.json` |
| K6. Meaning of "verified" | Applies to the completion report |

## Project Structure

### Documentation (this feature)

```text
specs/001-shortener/
├── spec.md
├── plan.md
└── tasks.md
```

### Source Code

```text
kernel/src/lib.rs        # schema!, Command, transition, apply_write, sql_write
server/src/{lib,main}.rs # Axum shell: HmacAuth, rpc_router, GET /:slug, LinkStore
proofs/
├── generated/           # h5i app extract output, never edited
├── Spec.lean            # St, allowed, applyWrite, Inv, Reachable, slugOk, targetOk
├── Commands.lean        # one lemma per command
├── Theorems.lean        # writes_of, authorized, invariants, owner_kept, clicks_kept,
│                        # others_unchanged, resolve_after, list_mine_exact
├── Apply.lean           # apply computes applyAll
├── Storage.lean         # PostgreSQL model, db_inv
└── Scenario.lean        # concrete accepted and refused runs
docker-compose.yml
h5i-app.toml
h5i-app.ui.json
README.md, LICENSE, .github/workflows/prove.yml
```

**Structure Decision**: kernel, server and proofs as separate directories, as
in every tutorial. The project starts from `h5i app new`.

## Verified Kernel Design (h5i)

### Kernel Boundary

**Kernel crate**: `kernel/` (`shortener_kernel`)

**Entry point**: `transition(actor, snapshot, command)`

**Tables** (`schema!`):

| Table | Key | Columns | Tenant-scoped |
| --- | --- | --- | --- |
| links | slug (`Text`) | owner, target (`Text`), clicks | yes (one tenant) |

Keying by slug makes `Link::put` replace a row with the same slug, so INV-01
holds by construction in `applyWrite`, as moderator keys do in the board. No
example used a `Text` key before. **Confirmed on 2026-11-27** with a spike
kernel: `key { slug: Text }` extracts, the generated `Schema.lean` builds, and
`put` keeps slugs distinct via `nodup_upsert` (theorem
`Spike.put_keeps_slugs_unique`). The fallback (a `u64` id from a counter) is
not needed.

**Constants**: `MAX_SLUG = 32`, `MAX_TARGET = 2048`.

**Commands**:

| Command | Accepted when | Writes | Refusal |
| --- | --- | --- | --- |
| Shorten { slug, target } | slug 1–32 bytes, target valid, slug free | PutLink (owner = caller, clicks 0) | BadSlug, BadTarget, SlugTaken |
| ShortenGenerated { seed, target } | target valid, `encode_slug(seed)` free | PutLink (slug = `encode_slug(seed)`) | BadTarget, SlugTaken |
| Retarget { slug, target } | link exists, caller is owner, target valid | PutLink (same slug, owner, clicks) | NotFound, Forbidden, BadTarget |
| Delete { slug } | link exists, caller is owner | DelLink | NotFound, Forbidden |
| Resolve { slug } | link exists | PutLink (clicks + 1, staying at `u64::MAX`) | NotFound |
| ListMine | always | nothing | |

Check order: validate the input first, then existence, then ownership, so
each refusal has one cause.

`encode_slug(seed)` writes `seed` in base 36 (`0-9a-z`): 1 to 13 bytes, so
always a valid slug. A generated slug can collide with a chosen one; the
kernel refuses with `SlugTaken` and the shell retries with a new seed.

`targetOk t`: `t` starts with `http://` or `https://` and has at most 2048
bytes, checked with a byte loop (no `starts_with`).

`GET /:slug` calls `Resolve` with a fixed principal. Resolve never reads the
caller, so that choice affects nothing.

**Shell responsibilities**: HMAC token check and `Principal` construction,
the seed for generated slugs (random, retried on `SlugTaken`), JSON decoding,
the `302` redirect with `Location`, status codes, idempotent retries,
PostgreSQL.

### Proof Map

`allowed` in `proofs/Spec.lean` is the policy for AUTH-01 and AUTH-02: each
write of an accepted command must be allowed for the caller in the pre-state.

- `PutLink l` by `u`: a new link (slug free, `l.owner = u`, clicks 0, slug and
  target valid); or a retarget (link exists with owner `u`, same owner and
  clicks, target valid); or a click (link exists, only clicks changes, to
  `min(clicks + 1, u64::MAX)`).
- `DelLink slug` by `u`: the link exists and its owner is `u`.

`Inv` holds `slug_keys` (slugs distinct) and `valid` (every link has `slugOk`
and `targetOk`).

| ID | Theorem | Statement (hypotheses ⇒ conclusion) | Mutant | UI node |
| --- | --- | --- | --- | --- |
| INV-01 | `shortener_kernel.Theorems.reachable_inv` | Reachable s ⇒ slugs distinct (`slug_keys`) | `inv_01_link_appended` | `inv-01` |
| INV-02 | `shortener_kernel.Theorems.owner_kept` | Inv s ∧ accepted ⇒ a link with the same slug in s and s' has the same owner | `inv_02_shorten_over_taken` | `inv-02` |
| INV-03 | `shortener_kernel.Theorems.reachable_inv` | Reachable s ⇒ every link satisfies `slugOk` and `targetOk` (`valid`) | `inv_03_empty_slug` | `inv-03` |
| INV-04 | `shortener_kernel.Theorems.clicks_kept` | Inv s ∧ accepted ⇒ a link with the same slug in s and s' has clicks' ≥ clicks | `inv_04_clicks_wrap` | `inv-04` |
| AUTH-01 | `shortener_kernel.Theorems.authorized_reachable` | Reachable s ∧ accepted ⇒ every PutLink that changes a target is by the owner | `auth_01_retarget_any_link` | `auth-01` |
| AUTH-02 | `shortener_kernel.Theorems.authorized_reachable` | Reachable s ∧ accepted ⇒ every DelLink is by the owner | `auth_02_delete_any_link` | `auth-02` |
| AUTH-01, AUTH-02 | `shortener_kernel.Theorems.others_unchanged` | accepted Retarget or Delete of `x` ⇒ every link with slug ≠ `x` is the same in s and s' | (covered by the two above) | `auth-01`, `auth-02` |
| RES-01 | `shortener_kernel.Theorems.resolve_after` | accepted Shorten or Retarget of `x` to `t` ⇒ Resolve `x` in s' returns `t`; accepted Delete of `x` ⇒ Resolve `x` in s' returns NotFound; any other accepted command leaves `x`'s target unchanged | `res_01_retarget_keeps_old` | `res-01` |
| LIST-01 | `shortener_kernel.Theorems.list_mine_exact` | ListMine by `u` in s ⇒ reply = the links of s whose owner is `u` | `list_01_list_all` | `list-01` |

"Accepted" is `transition a s c = ok (Ok (ws, r))`; s' is `applyAll s ws`.
Reachable states are those built from the empty state by accepted commands,
so rows written outside the kernel are not covered. #747's "for every order
in which requests commit" follows from `reachable_inv`: the framework runs
each command in a SERIALIZABLE transaction, so every committed history is
some sequence of accepted commands.

`Scenario.lean`: Alice shortens `docs`; the state is `Reachable`; Bob's
Shorten of `docs` is refused with `SlugTaken`; Bob's Retarget and Delete are
refused with `Forbidden`; Resolve returns Alice's target. This shows the
theorems' hypotheses can be met.

### Mutants

The `old` strings must match the kernel exactly once, so `retarget` and
`delete` phrase their owner checks differently. #747 requires at least two,
one dropping the owner check on `retarget` (`auth_01_retarget_any_link`).

```toml
[[mutant]]
name = "inv_01_link_appended"
old = "Write::PutLink(l) => Link::put(&mut s.links, l),"
new = "Write::PutLink(l) => s.links.push(l),"

[[mutant]]
name = "inv_02_shorten_over_taken"
old = "if is_taken(&s.links, &slug) {"
new = "if false {"

[[mutant]]
name = "inv_03_empty_slug"
old = "s.len() > 0 && s.len() <= MAX_SLUG"
new = "s.len() <= MAX_SLUG"

[[mutant]]
name = "inv_04_clicks_wrap"
old = "if l.clicks == u64::MAX { l.clicks } else { l.clicks + 1 }"
new = "if l.clicks == u64::MAX { 0 } else { l.clicks + 1 }"

[[mutant]]
name = "auth_01_retarget_any_link"
old = "if l.owner != user {"
new = "if false {"

[[mutant]]
name = "auth_02_delete_any_link"
old = "if l.owner == user {"
new = "if true {"

[[mutant]]
name = "res_01_retarget_keeps_old"
old = "target: target.clone(), clicks: l.clicks"
new = "target: l.target.clone(), clicks: l.clicks"

[[mutant]]
name = "list_01_list_all"
old = "if s.links[i].owner == user {"
new = "if true {"
```

INV-01's mutant edits `apply_write`, not `transition`: the spec's
`applyWrite` keeps slug keys unique by construction, so the defect is a Rust
`apply` that disagrees with it (the board's INV-05 works the same way).

As in the board, `h5i app mutate` reports the first proof that breaks, which
is usually the per-command lemma in `Commands.lean`. A caught mutant shows the
proofs constrain that behavior, not which Proof Map theorem fails on its own.

### Trust Boundary and Shell Tests

| Spec item | h5i-app.ui.json node | HTTP test |
| --- | --- | --- |
| The bearer token identifies the caller | boundary `b-auth` | none |
| `GET /:slug` resolves with a fixed principal | boundary `b-redirect` | README `curl -I` |
| The slug seed comes from the shell | boundary `b-seed` | none |
| JSON decoding, the redirect, status codes, retries | boundaries `b-json`, `b-retry` | none |
| PostgreSQL runs the SQL as modeled; schema matches | boundary `b-engine`, assumption `a-schema` | none |
| SERIALIZABLE makes concurrent commands behave as some sequence, so "unique for every commit order" holds only assuming it | boundary `b-serializable` | none |
| Charon, Aeneas and Lean are faithful | boundary `b-extraction` | none |

### `h5i-app.toml` check list

```toml
[check]
theorems = [
    "shortener_kernel.Theorems.reachable_inv",        # INV-01, INV-03
    "shortener_kernel.Theorems.owner_kept",           # INV-02
    "shortener_kernel.Theorems.clicks_kept",          # INV-04
    "shortener_kernel.Theorems.authorized_reachable", # AUTH-01, AUTH-02
    "shortener_kernel.Theorems.others_unchanged",     # AUTH-01, AUTH-02
    "shortener_kernel.Theorems.resolve_after",        # RES-01
    "shortener_kernel.Theorems.list_mine_exact",      # LIST-01
    "shortener_kernel.Storage.db_inv",
]

[obligations]
panic-free = "shortener_kernel.Theorems.panic_free"
```

### Verification Gate

The feature is done when, for the current kernel:

1. `h5i app lint` reports no unexplained warnings.
2. `h5i app prove` passes with every Proof Map theorem in `[check].theorems`.
3. `h5i app mutate` reports every Proof Map mutant as caught.
4. `curl -I localhost:8080/<slug>` returns `302` with the stored `Location`.
5. CI runs `h5i app prove` on every push and passes.
