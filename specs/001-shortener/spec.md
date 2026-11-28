# Feature Specification: Link shortener

**Feature Branch**: `001-shortener`

**Created**: 2026-11-22

**Status**: Draft

**Input**: h5i-dev/h5i#747: "A link shortener looks trivial until two users
ask for the same slug at the same moment. Build one with h5i-app, prove in
Lean 4 that slugs stay unique for every order in which requests commit, and
that only the owner can change where a link points."

## User Scenarios & Testing *(mandatory)*

### User Story 1 - Shorten and follow a link (Priority: P1)

A user picks a slug (or lets the shortener generate one) for a long URL.
Anyone who opens `/<slug>` is redirected to that URL.

**Why this priority**: Without shortening and resolving there is no shortener.

**Independent Test**: Shorten a link as Alice, then `curl -I /<slug>` and
check the `Location` header.

**Acceptance Scenarios**:

1. **Given** no link `docs`, **When** Alice shortens `https://h5i.dev` as
   `docs`, **Then** Alice owns `docs` and resolving it returns
   `https://h5i.dev`.
2. **Given** Alice owns `docs`, **When** Bob shortens anything as `docs`,
   **Then** it is refused with `SlugTaken` and Alice's link is unchanged.
3. **Given** any state, **When** a user shortens with an empty slug or one
   longer than 32 bytes, **Then** it is refused with `BadSlug`.
4. **Given** any state, **When** a user shortens a target that does not start
   with `http://` or `https://`, **Then** it is refused with `BadTarget`.

---

### User Story 2 - Retarget and delete my links (Priority: P2)

Owners change where their links point, or delete them.

**Why this priority**: Links need corrections, but the shortener works
without them.

**Independent Test**: Retarget and delete Alice's link as Alice and as Bob.

**Acceptance Scenarios**:

1. **Given** Alice owns `docs`, **When** Bob retargets it, **Then** it is
   refused with `Forbidden` and nothing changes.
2. **Given** Alice owns `docs`, **When** Alice retargets it to
   `https://h5i.dev/manual`, **Then** resolving `docs` returns the new target.
3. **Given** Alice owns `docs`, **When** Alice deletes it, **Then** resolving
   `docs` returns `NotFound`, and anyone may shorten a new link as `docs`.

---

### User Story 3 - List my links (Priority: P3)

A user sees all of their own links, and nobody else's.

**Why this priority**: Convenient, but not needed to shorten or follow links.

**Independent Test**: Alice and Bob each shorten links; each lists theirs.

**Acceptance Scenarios**:

1. **Given** Alice owns `a` and `b` and Bob owns `c`, **When** Alice lists her
   links, **Then** she sees exactly `a` and `b`.

---

### Edge Cases

- A generated slug that is already taken is refused with `SlugTaken`; the
  shell may retry with a new value.
- Resolving a link whose click count is at the top of the `u64` range
  redirects normally and leaves the count at the top (it never wraps to 0).
- Retargeting or deleting a slug that does not exist returns `NotFound`.
- Slugs may contain any bytes, but one containing `/` or `?` cannot be
  reached through `GET /:slug`.

## Requirements *(mandatory)*

### Functional Requirements

- **FR-001**: Users MUST be able to shorten a target with a chosen slug of 1
  to 32 bytes.
- **FR-002**: Users MUST be able to shorten a target with a slug generated
  from a value the shell passes in, so the kernel stays pure.
- **FR-003**: Targets MUST start with `http://` or `https://` and be at most
  2048 bytes.
- **FR-004**: Anyone MUST be able to resolve a slug, through `POST /rpc` or
  `GET /:slug` (a redirect). Each successful resolve adds one click.
- **FR-005**: Owners MUST be able to retarget and delete their own links.
- **FR-006**: Users MUST be able to list their own links.
- **FR-007**: Each refusal MUST use its own error: `SlugTaken`, `BadSlug`,
  `BadTarget`, `NotFound`, `Forbidden`.

### Key Entities

- **Link**: slug (the key), owner, target, click count.
- **User**: identified by the bearer token. All users share one space of
  slugs (a single tenant).

## Success Criteria *(mandatory)*

### Measurable Outcomes

- **SC-001**: Every INV, AUTH, RES and LIST rule below has a theorem that
  passes `h5i app prove`, with no `sorry` and only the standard axioms.
- **SC-002**: Every mutant in the plan is caught by `h5i app mutate`.

## Assumptions

- One shared tenant: slugs are unique across the whole shortener, so
  `GET /:slug` needs no organization.
- Retargeting keeps the click count.
- Deleting a link frees its slug for anyone.
- Who may see a link's target is out of scope: anyone with the slug resolves
  it.
- Rate limits, spam and malicious-URL checks are out of scope.

## Invariants and Authorization *(mandatory for h5i-app features)*

### State Invariants

- **INV-01**: No two links share a slug, in every reachable state.
  - **Broken when**: Shorten does not check whether the slug is taken.
- **INV-02**: A link's owner never changes.
  - **Broken when**: Retarget stores the caller as the new owner.
- **INV-03**: Every stored link has a slug of 1 to 32 bytes and a target that
  starts with `http://` or `https://`.
  - **Broken when**: An empty slug is accepted.
- **INV-04**: A link's click count never goes down while the link exists.
  - **Broken when**: Resolve at the top of the `u64` range wraps the count
    to 0.

### Authorization Rules

- **AUTH-01**: Only the owner retargets a link; every other link is unchanged.
  - **Broken when**: Bob's Retarget of Alice's link is accepted. (Required by
    #747 as a mutant.)
- **AUTH-02**: Only the owner deletes a link; every other link is unchanged.
  - **Broken when**: Bob's Delete of Alice's link is accepted.

### Behavior

- **RES-01**: Resolve returns the target stored by the last successful
  Shorten or Retarget of that slug, or `NotFound` after a Delete.
  - **Broken when**: Retarget writes the new target to a different slug.
- **LIST-01**: ListMine contains every link the caller owns and no link
  anyone else owns.
  - **Broken when**: ListMine returns every link.

### Trust Boundary

- The bearer token identifies the caller; token checking and the mapping from
  token to user are shell code.
- `GET /:slug` takes no token; the shell calls Resolve for an anonymous
  caller.
- The value used to generate a slug comes from the shell.
- JSON decoding, the redirect response and status codes are shell code.
- PostgreSQL runs the rendered SQL as modeled, and the schema matches the
  model.
- Each command runs in a SERIALIZABLE transaction, so concurrent requests
  behave as some sequence of commands. Unique slugs are proven for every
  sequence; for requests at the same moment they hold *assuming* this. The
  README and the showcase PR say so, rather than claiming Lean proved the
  concurrent case alone.
- Charon, Aeneas and Lean translate and check faithfully.
