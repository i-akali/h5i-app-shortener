# h5i-app-shortener

A link shortener built with [h5i-app](https://github.com/h5i-dev/h5i), with
Lean 4 proofs that slugs stay unique and that only a link's owner can change
or delete it.

The application logic is a pure Rust kernel (`kernel/src/lib.rs`).
`h5i app extract` translates it to Lean with Charon and Aeneas, and the proofs
in `proofs/` are about that translation, so they are about the code that runs.
The server (`server/`) only moves data between HTTP, JSON and PostgreSQL; every
decision comes from the kernel.

## What is proven

`h5i app check` builds every proof with no `sorry` and no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. The promises are in
[`specs/001-shortener/spec.md`](specs/001-shortener/spec.md).

| Promise | Theorem (`proofs/`) |
|---|---|
| INV-01: no two links share a slug, in every reachable state | `Theorems.reachable_inv`, and on PostgreSQL `Storage.db_inv` |
| INV-02: a link's owner never changes | `Theorems.owner_kept` |
| INV-03: every slug has 1 to 32 bytes, every target starts with `http://` or `https://` | `Theorems.reachable_inv` |
| INV-04: click counts never go down (they stop at the maximum) | `Theorems.clicks_kept` |
| AUTH-01, AUTH-02: only the owner retargets or deletes a link, and every other link is left unchanged | `Theorems.authorized_reachable`, `Theorems.others_unchanged` |
| RES-01: `resolve` returns the target of the last successful `shorten` or `retarget`, or `not_found` after a `delete` | `Theorems.resolve_reply`, `target_after_put`, `gone_after_delete`, `target_kept` |
| LIST-01: `list_mine` contains the caller's links and nobody else's | `Theorems.list_mine_exact` |
| The kernel never panics, and a generated slug is always valid | `Theorems.panic_free`, `Commands.encode_slug_spec` |

`Apply.lean` proves the kernel's `apply` computes what the theorems talk
about, `Storage.lean` that the SQL the server runs stores it, and
`Scenario.lean` plays out a concrete run (an accepted `shorten`, a refused
`retarget`), so the theorems' hypotheses can be met.

**Uniqueness is proven for every order in which requests commit, assuming the
database runs each command in its own SERIALIZABLE transaction**, as
`h5i-app-pg` does. Two requests for the same slug at the same moment are
serialized by PostgreSQL; Lean proves each order keeps slugs unique, not that
PostgreSQL serializes correctly.

**Not proven** (trusted shell code): the tokens and who the caller is, JSON
decoding, status codes, the `302` redirect itself, the random seed for
generated slugs, and PostgreSQL's own behavior.

## Run it

Needs Rust and Docker. From the repository root:

```
docker compose up -d --wait
export DATABASE_URL=postgres://h5i:h5i@127.0.0.1:55433/h5i H5I_APP_SECRET=dev-secret
ALICE=$(H5I_APP_ISSUE=1:1 cargo run -q -p h5i-app-shortener-server)   # user 1
BOB=$(H5I_APP_ISSUE=1:2 cargo run -q -p h5i-app-shortener-server)     # user 2
cargo run -q -p h5i-app-shortener-server &                            # serves 127.0.0.1:8080

rpc() { curl -s -H "Authorization: Bearer $1" -H 'content-type: application/json' -d "$2" localhost:8080/rpc; echo; }
```

Alice shortens a link, and anyone can follow it:

```
rpc $ALICE '{"cmd":"shorten","slug":"docs","target":"https://github.com/h5i-dev/h5i"}'   # {"slug":"docs"}
curl -I localhost:8080/docs                                                         # 302, location: https://github.com/h5i-dev/h5i
```

Bob can neither take her slug nor point it somewhere else:

```
rpc $BOB '{"cmd":"shorten","slug":"docs","target":"https://evil.example"}'    # {"error":"slug_taken"}
rpc $BOB '{"cmd":"retarget","slug":"docs","target":"https://evil.example"}'   # {"error":"forbidden"}
```

Without a slug, the server picks one:

```
rpc $BOB '{"cmd":"shorten","target":"https://example.com"}'   # {"slug":"..."}
rpc $ALICE '{"cmd":"list_mine"}'                              # Alice's links only, with click counts
```

The other commands are `{"cmd":"retarget","slug":...,"target":...}`,
`{"cmd":"delete","slug":...}` and `{"cmd":"resolve","slug":...}`. Refusals
are `bad_slug`, `bad_target`, `slug_taken`, `not_found` and `forbidden`.

Stop with `kill %1` and `docker compose down`.

## Check the proofs

Needs [h5i](https://github.com/h5i-dev/h5i) with its Charon, Aeneas and Lean
(`h5i app doctor` checks the versions).

```
h5i app prove    # extract the kernel to Lean, then build and gate the proofs
h5i app mutate   # plant each bug listed in h5i-app.toml; every one must break a proof
```

`h5i app mutate` plants eight bugs, one per promise, among them dropping the
owner check on `retarget`. Each one breaks a proof:

```
8/8 caught, 0 survived, 0 invalid
```

## Layout

| Path | Contents |
|---|---|
| `kernel/src/lib.rs` | the application logic the proofs are about |
| `server/src/` | the HTTP server: `POST /rpc`, `GET /{slug}`, PostgreSQL |
| `proofs/Spec.lean` | the promises in Lean: the permission policy, the invariants |
| `proofs/Commands.lean` | what each command writes when it succeeds |
| `proofs/Theorems.lean` | the theorems in the table above |
| `proofs/Apply.lean`, `Storage.lean` | the proofs carried down to `apply` and the database |
| `proofs/Scenario.lean` | a concrete run |
| `proofs/generated/` | Lean extracted from `kernel/` by `h5i app extract`; never edit |
| `specs/001-shortener/` | the spec and plan, with the promise IDs |
| `h5i-app.toml` | what `h5i app` extracts, gates and mutates |

## License

Apache-2.0, the same as h5i. See [LICENSE](LICENSE).
