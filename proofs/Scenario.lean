import Theorems
/-!
# A concrete run

A real run meets the theorems' hypotheses: Alice shortens `docs` to
`http://a`. Then Bob cannot retarget it, and following it replies `http://a`.
-/
open Aeneas Aeneas.Std Result h5i_app_shortener_kernel h5i_app_shortener_kernel.Spec
  h5i_app_shortener_kernel.Commands h5i_app_shortener_kernel.Theorems H5iAppLib

namespace h5i_app_shortener_kernel.Scenario

def alice : Principal := ⟨0#u64, 1#u64⟩
def bob : Principal := ⟨0#u64, 2#u64⟩
/-- `docs` -/
def docs : alloc.vec.Vec U8 := alloc.vec.Vec.from [100#u8, 111#u8, 99#u8, 115#u8] (by scalar_tac)
/-- `http://a` -/
def urlA : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from [104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8, 47#u8, 97#u8] (by scalar_tac)
/-- `http://b` -/
def urlB : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from [104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8, 47#u8, 98#u8] (by scalar_tac)

/-- Alice's link: `docs` → `http://a`, no clicks yet. -/
def link : Link := ⟨docs, 1#u64, urlA, 0#u64⟩

/-- No links. -/
def s0 : Snapshot := ⟨alloc.vec.Vec.new Link⟩
/-- Alice's link only. -/
def s1 : Snapshot := ⟨alloc.vec.Vec.from [link] (by scalar_tac)⟩

theorem run {a s c r} {P : alloc.vec.Vec Write → Prop}
    (h : transition a s c ⦃ o => ∃ ws, o = .Ok (ws, r) ∧ P ws ⦄) :
    ∃ ws, transition a s c = ok (.Ok (ws, r)) ∧ P ws := by
  obtain ⟨o, ho, ws, rfl, hp⟩ := (WP.spec_equiv_exists _ _).1 h
  exact ⟨ws, ho, hp⟩

/-- With no links, Alice shortens `docs` to `http://a`. -/
theorem shorten_docs :
    transition alice s0 (.Shorten docs urlA) ⦃ r => ∃ ws, r = .Ok (ws, .Created docs) ∧ ws.val = [.PutLink link] ⦄ := by
  simp only [transition]; unfold shorten put_new
  repeat' (first | step | split)
  all_goals simp_all [s0, alice, docs, urlA, link, slugOk, targetOk, http, https]

/-- The shortener reaches `s1`. -/
theorem s1_reachable : Reachable (Snapshot.toSt s1) := by
  have h0 : Reachable (Snapshot.toSt s0) := by
    have : Snapshot.toSt s0 = init := by simp [Snapshot.toSt, s0, init]
    rw [this]; exact .init
  obtain ⟨ws, ht, hws⟩ := run shorten_docs
  have := Reachable.step h0 ht
  rwa [hws, show applyAll (Snapshot.toSt s0) [.PutLink link] = Snapshot.toSt s1 by
    simp [applyAll, applyWrite, Snapshot.toSt, s0, s1, upsert]] at this

/-- Bob does not own `docs`, so he cannot retarget it. -/
theorem bob_cannot_retarget : transition bob s1 (.Retarget docs urlB) = ok (.Err .Forbidden) := by
  apply eq_ok_of_spec
  simp only [transition]; unfold retarget
  repeat' (first | step | split)
  all_goals simp_all [s1, bob, link, docs, urlB, targetOk, http, https]

/-- Anyone who follows `docs` gets `http://a`. -/
theorem resolve_docs : ∃ ws, transition bob s1 (.Resolve docs) = ok (.Ok (ws, .Target urlA)) :=
  (resolve_reply bob s1 docs).2 link (by simp [findLink, Snapshot.toSt, s1, link])

/-- `docs` is taken, so Bob cannot shorten it too. -/
theorem slug_taken : transition bob s1 (.Shorten docs urlB) = ok (.Err .SlugTaken) := by
  apply eq_ok_of_spec
  simp only [transition]; unfold shorten put_new
  repeat' (first | step | split)
  all_goals simp_all [s1, link, docs, urlB, slugOk, targetOk, http, https]

end h5i_app_shortener_kernel.Scenario
