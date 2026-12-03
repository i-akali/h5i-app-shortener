import H5iAppShortenerKernel
import H5iAppLib
/-!
# What the link shortener should do

The file to review: the permission policy, what a write does, and the
invariants, on plain lists and natural numbers.
-/
open Aeneas Aeneas.Std h5i_app_shortener_kernel

namespace h5i_app_shortener_kernel.Spec

/-- The state as a list of links. -/
structure St where
  links : List Link

def Snapshot.toSt (s : Snapshot) : St :=
  ⟨s.links.val⟩

/-- The link with this slug, if any. -/
def findLink (s : St) (slug : alloc.vec.Vec U8) : Option Link :=
  s.links.find? (fun l => l.slug = slug)

/-- A slug has 1 to 32 bytes (INV-03). -/
def slugOk (t : List U8) : Prop :=
  0 < t.length ∧ t.length ≤ 32

/-- The bytes of `http://` and `https://`. -/
def http : List U8 := [104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8, 47#u8]
def https : List U8 := [104#u8, 116#u8, 116#u8, 112#u8, 115#u8, 58#u8, 47#u8, 47#u8]

/-- A target starts with `http://` or `https://` and has at most 2048 bytes
(INV-03). -/
def targetOk (t : List U8) : Prop :=
  t.length ≤ 2048 ∧ (http <+: t ∨ https <+: t)

/-- One more click, stopping at the largest `u64` (INV-04). -/
def bump (c : Nat) : Nat := min (c + 1) U64.max

/-- The policy: may user `u` make write `w` in state `s`? -/
def allowed (s : St) (u : Nat) : Write → Prop
  | .PutLink l =>
    -- A new link: the slug is free, `u` owns it, no clicks yet, valid slug and target.
    (findLink s l.slug = none ∧ l.owner.val = u ∧ l.clicks.val = 0 ∧
      slugOk l.slug.val ∧ targetOk l.target.val) ∨
    -- A retarget (AUTH-01): `u` owns the link; owner and clicks stay the same.
    (∃ q, findLink s l.slug = some q ∧ q.owner.val = u ∧
      l.owner = q.owner ∧ l.clicks = q.clicks ∧ targetOk l.target.val) ∨
    -- A click, by anyone: only the count changes, by one, up to the maximum.
    (∃ q, findLink s l.slug = some q ∧
      l.owner = q.owner ∧ l.target = q.target ∧ l.clicks.val = bump q.clicks.val)
  | .DelLink slug =>
    -- The owner deletes an existing link (AUTH-02).
    ∃ q, findLink s slug = some q ∧ q.owner.val = u

/-- What a write does to the state. `H5iAppLib.upsert` replaces the link with
the same slug, or appends it. -/
def applyWrite (s : St) : Write → St
  | .PutLink l => { s with links := H5iAppLib.upsert (·.slug) l s.links }
  | .DelLink slug => { s with links := s.links.filter (fun l => ¬(l.slug = slug)) }

def applyAll (s : St) (ws : List Write) : St := ws.foldl applyWrite s

/-- Facts that hold in every state the shortener can reach. -/
structure Inv (s : St) : Prop where
  /-- INV-01: no two links share a slug. -/
  slug_keys : (s.links.map (·.slug)).Nodup
  /-- INV-03: every link has a valid slug and target. -/
  valid : ∀ l ∈ s.links, slugOk l.slug.val ∧ targetOk l.target.val

def init : St := ⟨[]⟩

/-- The states reachable from no links by successful commands. -/
inductive Reachable : St → Prop
  | init : Reachable init
  | step {a s c ws r} : Reachable (Snapshot.toSt s) → transition a s c = .ok (.Ok (ws, r)) →
      Reachable (applyAll (Snapshot.toSt s) ws.val)

end h5i_app_shortener_kernel.Spec
