import Commands
/-!
# Theorems about the link shortener

`writes_of` sums up `Commands.lean`: a successful command does one of five
things. Most theorems split on those five and never look at the code.
-/
open Aeneas Aeneas.Std Result h5i_app_shortener_kernel h5i_app_shortener_kernel.Spec
  h5i_app_shortener_kernel.Commands H5iAppLib

namespace h5i_app_shortener_kernel.Theorems

/-! ## Looking up a slug -/

theorem findLink_mem {s : St} {x : alloc.vec.Vec U8} {q : Link} (h : findLink s x = some q) :
    q ∈ s.links ∧ q.slug = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findLink_none {s : St} {x : alloc.vec.Vec U8} (h : findLink s x = none) :
    ∀ q ∈ s.links, q.slug ≠ x := by
  intro q hq he
  simp only [findLink, List.find?_eq_none] at h
  exact h q hq (by simpa using he)

/-- With unique slugs, every link is what looking up its slug finds. -/
theorem findLink_of_mem {s : St} (hk : (s.links.map (·.slug)).Nodup) {q : Link} (hq : q ∈ s.links) :
    findLink s q.slug = some q := by
  cases hf : findLink s q.slug with
  | none => exact absurd rfl (findLink_none hf q hq)
  | some p =>
    obtain ⟨hp, he⟩ := findLink_mem hf
    rw [List.inj_on_of_nodup_map hk hp hq he]

theorem same_link {s : St} (hi : Inv s) {p q : Link} (hp : p ∈ s.links) (hq : q ∈ s.links)
    (h : p.slug = q.slug) : p = q :=
  List.inj_on_of_nodup_map hi.slug_keys hp hq h

/-! ## What a successful command writes -/

/-- What a successful command writes, in five cases. -/
theorem writes_of (a : Principal) (s : Snapshot) (c : Command) ws r
    (h : transition a s c = .ok (.Ok (ws, r))) :
    let st := Snapshot.toSt s
    -- ListMine: nothing.
    ws.val = [] ∨
    -- Shorten, ShortenGenerated: a new link under a free, valid slug.
    (∃ slug t, slugOk slug.val ∧ targetOk t.val ∧ findLink st slug = none ∧
      ws.val = [.PutLink ⟨slug, a.user, t, 0#u64⟩]) ∨
    -- Retarget: a new target for one of the caller's links.
    (∃ slug t q, targetOk t.val ∧ findLink st slug = some q ∧ q.owner = a.user ∧
      ws.val = [.PutLink ⟨slug, q.owner, t, q.clicks⟩]) ∨
    -- Delete: one of the caller's links.
    (∃ slug q, findLink st slug = some q ∧ q.owner = a.user ∧ ws.val = [.DelLink slug]) ∨
    -- Resolve: one more click on an existing link.
    (∃ slug q, ∃ n : U64, findLink st slug = some q ∧ n.val = bump q.clicks.val ∧
      ws.val = [.PutLink { q with clicks := n }]) := by
  intro st
  cases c with
  | Shorten slug t =>
    obtain ⟨hs, ht, hf, hws⟩ := post_of_ok (shorten_spec a.user s slug t) h ws r rfl
    exact .inr (.inl ⟨slug, t, hs, ht, hf, hws⟩)
  | ShortenGenerated seed t =>
    obtain ⟨slug, hs, ht, hf, hws⟩ := shorten_generated_ok a.user s seed t h
    exact .inr (.inl ⟨slug, t, hs, ht, hf, hws⟩)
  | Retarget slug t =>
    obtain ⟨ht, q, hq, ha, hws⟩ := post_of_ok (retarget_spec a.user s slug t) h ws r rfl
    exact .inr (.inr (.inl ⟨slug, t, q, ht, hq, ha, hws⟩))
  | Delete slug =>
    obtain ⟨⟨q, hq, ha⟩, hws⟩ := post_of_ok (delete_spec a.user s slug) h ws r rfl
    exact .inr (.inr (.inr (.inl ⟨slug, q, hq, ha, hws⟩)))
  | Resolve slug =>
    obtain ⟨q, hq, -, n, hn, hws⟩ := post_of_ok (resolve_spec s slug) h ws r rfl
    exact .inr (.inr (.inr (.inr ⟨slug, q, n, hq, hn, hws⟩)))
  | ListMine =>
    exact .inl (post_of_ok (list_mine_spec a.user s) h ws r rfl).1

/-! ## Never crashes -/

/-- No command makes the kernel fail: no panic, overflow or bad index. -/
theorem transition_total (a : Principal) (s : Snapshot) (c : Command) :
    ∃ r, transition a s c = ok r := by
  cases c <;> simp only [transition]
  · exact ok_of (shorten_spec _ _ _ _)   -- Shorten
  · exact ok_of (shorten_generated_spec _ _ _ _)   -- ShortenGenerated
  · exact ok_of (retarget_spec _ _ _ _)   -- Retarget
  · exact ok_of (delete_spec _ _ _)     -- Delete
  · exact ok_of (resolve_spec _ _)       -- Resolve
  · exact ok_of (list_mine_spec _ _)       -- ListMine

/-- Panic freedom, as `H5iAppLib.Obligation.PanicFree` states it. -/
theorem panic_free : H5iAppLib.Obligation.PanicFree transition :=
  H5iAppLib.Obligation.panicFree_of_total transition_total

/-! ## Permissions (AUTH-01, AUTH-02) -/

/-- The policy allows every write of a successful command, judged against the
state before it. -/
theorem authorized (a : Principal) (s : Snapshot) (c : Command) ws r
    (h : transition a s c = .ok (.Ok (ws, r))) :
    ∀ w ∈ ws.val, allowed (Snapshot.toSt s) a.user.val w := by
  rcases writes_of a s c ws r h with
    hws | ⟨slug, t, hs, ht, hf, hws⟩ | ⟨slug, t, q, ht, hq, ha, hws⟩ | ⟨slug, q, hq, ha, hws⟩ |
    ⟨slug, q, n, hq, hn, hws⟩ <;> rw [hws] <;> intro w hw
  · simp at hw
  all_goals simp only [List.mem_singleton] at hw; subst hw
  · -- A new link by the caller.
    exact .inl ⟨hf, rfl, by simp, hs, ht⟩
  · -- A retarget: the caller owns the link.
    exact .inr (.inl ⟨q, hq, by rw [ha], rfl, rfl, ht⟩)
  · -- A delete: the caller owns the link.
    exact ⟨q, hq, by rw [ha]⟩
  · -- A click: same owner and target, one more click.
    have he := (findLink_mem hq).2
    exact .inr (.inr ⟨q, by show findLink _ q.slug = _; rw [he]; exact hq, rfl, rfl, hn⟩)

/-! ## Invariants (INV-01, INV-03) -/

/-- Saving a link with a valid slug and target keeps the invariants. -/
theorem inv_put {s : St} (hi : Inv s) (l : Link) (hs : slugOk l.slug.val) (ht : targetOk l.target.val) :
    Inv (applyWrite s (.PutLink l)) where
  slug_keys := nodup_upsert (·.slug) l hi.slug_keys
  valid z hz := by
    rcases mem_upsert_of hz with rfl | hz
    · exact ⟨hs, ht⟩
    · exact hi.valid z hz

theorem inv_del {s : St} (hi : Inv s) (x : alloc.vec.Vec U8) : Inv (applyWrite s (.DelLink x)) where
  slug_keys := nodup_map_filter _ _ _ hi.slug_keys
  valid z hz := hi.valid z (List.mem_filter.1 hz).1

/-- Successful commands keep the invariants. -/
theorem inv_preserved (a : Principal) (s : Snapshot) (c : Command) ws r
    (hinv : Inv (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    Inv (applyAll (Snapshot.toSt s) ws.val) := by
  rcases writes_of a s c ws r h with
    hws | ⟨slug, t, hs, ht, hf, hws⟩ | ⟨slug, t, q, ht, hq, ha, hws⟩ | ⟨slug, q, hq, ha, hws⟩ |
    ⟨slug, q, n, hq, hn, hws⟩ <;> rw [hws] <;> simp only [applyAll, List.foldl_cons, List.foldl_nil]
  · exact hinv
  · exact inv_put hinv _ hs ht
  · -- Retarget: the slug is an existing link's, so it is valid.
    obtain ⟨hm, he⟩ := findLink_mem hq
    exact inv_put hinv _ (he ▸ (hinv.valid q hm).1) ht
  · exact inv_del hinv slug
  · -- A click keeps the slug and target.
    obtain ⟨hm, -⟩ := findLink_mem hq
    exact inv_put hinv _ (hinv.valid q hm).1 (hinv.valid q hm).2

theorem init_inv : Inv init := by
  constructor <;> simp [init]

/-- The invariants hold in every state the shortener can reach: slugs are
unique (INV-01), and every link has a valid slug and target (INV-03). -/
theorem reachable_inv {s : St} (h : Reachable s) : Inv s := by
  induction h with
  | init => exact init_inv
  | step _ ht ih => exact inv_preserved _ _ _ _ _ ih ht

/-- `authorized` on reachable states (AUTH-01, AUTH-02). -/
theorem authorized_reachable (a : Principal) (s : Snapshot) (c : Command) ws r
    (_hr : Reachable (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    ∀ w ∈ ws.val, allowed (Snapshot.toSt s) a.user.val w :=
  authorized a s c ws r h

/-! ## Owners and clicks across a step (INV-02, INV-04) -/

theorem le_bump (x : U64) : x.val ≤ bump x.val := by
  have := x.hBounds
  simp only [bump, U64.max_eq]; scalar_tac

/-- A link that exists before and after a command keeps its owner, and its
clicks do not go down. -/
theorem kept (a : Principal) (s : Snapshot) (c : Command) ws r
    (hinv : Inv (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    ∀ q ∈ (Snapshot.toSt s).links, ∀ p ∈ (applyAll (Snapshot.toSt s) ws.val).links,
      p.slug = q.slug → p.owner = q.owner ∧ q.clicks.val ≤ p.clicks.val := by
  intro q hq p hp hs
  rcases writes_of a s c ws r h with
    hws | ⟨slug, t, hs', ht, hf, hws⟩ | ⟨slug, t, q', ht, hq', ha, hws⟩ | ⟨slug, q', hq', ha, hws⟩ |
    ⟨slug, q', n, hq', hn, hws⟩ <;> rw [hws] at hp <;>
    simp only [applyAll, List.foldl_cons, List.foldl_nil, applyWrite] at hp
  · rw [same_link hinv hp hq hs]; exact ⟨rfl, Nat.le_refl _⟩
  · -- A new link: its slug was free, so it is not `q`.
    rcases mem_upsert_of hp with rfl | hp
    · exact absurd hs.symm (findLink_none hf q hq)
    · rw [same_link hinv hp hq hs]; exact ⟨rfl, Nat.le_refl _⟩
  · -- Retarget: same owner and clicks as the link it replaces, which is `q`.
    rcases mem_upsert_of hp with rfl | hp
    · obtain ⟨hm, he⟩ := findLink_mem hq'
      rw [same_link hinv hm hq (he.trans hs)]; exact ⟨rfl, Nat.le_refl _⟩
    · rw [same_link hinv hp hq hs]; exact ⟨rfl, Nat.le_refl _⟩
  · rw [same_link hinv (List.mem_filter.1 hp).1 hq hs]; exact ⟨rfl, Nat.le_refl _⟩
  · -- A click: same owner, one more click.
    rcases mem_upsert_of hp with rfl | hp
    · obtain ⟨hm, -⟩ := findLink_mem hq'
      rw [← same_link hinv hm hq hs]; exact ⟨rfl, hn ▸ le_bump q'.clicks⟩
    · rw [same_link hinv hp hq hs]; exact ⟨rfl, Nat.le_refl _⟩

/-- INV-02: no command changes the owner of a link. -/
theorem owner_kept (a : Principal) (s : Snapshot) (c : Command) ws r
    (hinv : Inv (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    ∀ q ∈ (Snapshot.toSt s).links, ∀ p ∈ (applyAll (Snapshot.toSt s) ws.val).links,
      p.slug = q.slug → p.owner = q.owner :=
  fun q hq p hp hs => (kept a s c ws r hinv h q hq p hp hs).1

/-- INV-04: no command lowers the click count of a link. -/
theorem clicks_kept (a : Principal) (s : Snapshot) (c : Command) ws r
    (hinv : Inv (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    ∀ q ∈ (Snapshot.toSt s).links, ∀ p ∈ (applyAll (Snapshot.toSt s) ws.val).links,
      p.slug = q.slug → q.clicks.val ≤ p.clicks.val :=
  fun q hq p hp hs => (kept a s c ws r hinv h q hq p hp hs).2

/-! ## Other links are left alone (AUTH-01, AUTH-02) -/

/-- A retarget or delete of `x` leaves every link with another slug exactly as
it was. -/
theorem others_unchanged (a : Principal) (s : Snapshot) (x : alloc.vec.Vec U8) (c : Command) ws r
    (hc : (∃ t, c = .Retarget x t) ∨ c = .Delete x)
    (hinv : Inv (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    ∀ l : Link, l.slug ≠ x →
      (l ∈ (applyAll (Snapshot.toSt s) ws.val).links ↔ l ∈ (Snapshot.toSt s).links) := by
  intro l hl
  rcases hc with ⟨t, rfl⟩ | rfl
  · obtain ⟨-, q, -, -, hws⟩ := post_of_ok (retarget_spec a.user s x t) h ws r rfl
    rw [hws]
    simp only [applyAll, List.foldl_cons, List.foldl_nil, applyWrite, mem_upsert_iff hinv.slug_keys]
    constructor
    · rintro (rfl | ⟨hm, -⟩)
      · exact absurd rfl hl
      · exact hm
    · intro hm; exact .inr ⟨hm, hl⟩
  · obtain ⟨-, hws⟩ := post_of_ok (delete_spec a.user s x) h ws r rfl
    rw [hws]
    simp [applyAll, applyWrite, hl]

/-! ## What `Resolve` sees afterwards (RES-01) -/

/-- `Resolve x` replies with the target of the link under `x`, or refuses with
`NotFound` when there is none. -/
theorem resolve_reply (a : Principal) (s : Snapshot) (x : alloc.vec.Vec U8) :
    (findLink (Snapshot.toSt s) x = none → transition a s (.Resolve x) = ok (.Err .NotFound)) ∧
    ∀ q, findLink (Snapshot.toSt s) x = some q →
      ∃ ws, transition a s (.Resolve x) = ok (.Ok (ws, .Target q.target)) := by
  obtain ⟨r, hr⟩ := ok_of (resolve_reply_spec s x)
  have hp := post_of_ok (resolve_reply_spec s x) hr
  simp only [transition]; rw [hr]
  exact ⟨fun hn => by rw [hp.1 hn], fun q hq => by obtain ⟨ws, hw⟩ := hp.2 q hq; exact ⟨ws, by rw [hw]⟩⟩

/-- After a successful `Shorten x t` or `Retarget x t`, the link under `x`
has target `t`, so `Resolve x` replies `t`. -/
theorem target_after_put (a : Principal) (s : Snapshot) (x t : alloc.vec.Vec U8) (c : Command) ws r
    (hc : c = .Shorten x t ∨ c = .Retarget x t)
    (hinv : Inv (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    ∃ l, findLink (applyAll (Snapshot.toSt s) ws.val) x = some l ∧ l.target = t := by
  have hi' := inv_preserved a s c ws r hinv h
  have hput : ∃ l : Link, l.slug = x ∧ l.target = t ∧ ws.val = [.PutLink l] := by
    rcases hc with rfl | rfl
    · obtain ⟨-, -, -, hws⟩ := post_of_ok (shorten_spec a.user s x t) h ws r rfl
      exact ⟨_, rfl, rfl, hws⟩
    · obtain ⟨-, q, -, -, hws⟩ := post_of_ok (retarget_spec a.user s x t) h ws r rfl
      exact ⟨_, rfl, rfl, hws⟩
  obtain ⟨l, hx, ht, hws⟩ := hput
  rw [hws] at hi' ⊢
  simp only [applyAll, List.foldl_cons, List.foldl_nil] at hi' ⊢
  refine ⟨l, ?_, ht⟩
  rw [← hx]
  exact findLink_of_mem hi'.slug_keys (mem_upsert_self _ _ _)

/-- After a successful `Delete x`, there is no link under `x`, so `Resolve x`
refuses with `NotFound`. -/
theorem gone_after_delete (a : Principal) (s : Snapshot) (x : alloc.vec.Vec U8) ws r
    (h : transition a s (.Delete x) = .ok (.Ok (ws, r))) :
    findLink (applyAll (Snapshot.toSt s) ws.val) x = none := by
  obtain ⟨-, hws⟩ := post_of_ok (delete_spec a.user s x) h ws r rfl
  rw [hws]
  simp [applyAll, applyWrite, findLink, List.find?_eq_none]

/-- Saving `l` keeps the target of every existing link, if `l` is new or has
the target of the link it replaces. -/
theorem put_keeps_targets {s : St} (hi : Inv s) (l : Link)
    (hl : ∀ q ∈ s.links, q.slug = l.slug → l.target = q.target) :
    ∀ q ∈ s.links, ∀ p ∈ (applyWrite s (.PutLink l)).links, p.slug = q.slug → p.target = q.target := by
  intro q hq p hp hs
  rcases mem_upsert_of hp with rfl | hp
  · exact hl q hq hs.symm
  · rw [same_link hi hp hq hs]

/-- Every command but `Retarget` keeps the target of every existing link. -/
theorem target_kept (a : Principal) (s : Snapshot) (c : Command) ws r
    (hc : ∀ x t, c ≠ .Retarget x t)
    (hinv : Inv (Snapshot.toSt s)) (h : transition a s c = .ok (.Ok (ws, r))) :
    ∀ q ∈ (Snapshot.toSt s).links, ∀ p ∈ (applyAll (Snapshot.toSt s) ws.val).links,
      p.slug = q.slug → p.target = q.target := by
  have hput : ∀ l : Link, ws.val = [.PutLink l] →
      (∀ q ∈ (Snapshot.toSt s).links, q.slug = l.slug → l.target = q.target) →
      ∀ q ∈ (Snapshot.toSt s).links, ∀ p ∈ (applyAll (Snapshot.toSt s) ws.val).links,
        p.slug = q.slug → p.target = q.target := by
    intro l hws hl
    rw [hws]
    exact put_keeps_targets hinv l hl
  cases c with
  | Shorten x t =>
    obtain ⟨-, -, hf, hws⟩ := post_of_ok (shorten_spec a.user s x t) h ws r rfl
    exact hput _ hws (fun q hq he => absurd he (findLink_none hf q hq))
  | ShortenGenerated seed t =>
    obtain ⟨x, -, -, hf, hws⟩ := shorten_generated_ok a.user s seed t h
    exact hput _ hws (fun q hq he => absurd he (findLink_none hf q hq))
  | Retarget x t => exact absurd rfl (hc x t)
  | Delete x =>
    obtain ⟨-, hws⟩ := post_of_ok (delete_spec a.user s x) h ws r rfl
    intro q hq p hp hs
    rw [hws] at hp
    simp only [applyAll, List.foldl_cons, List.foldl_nil, applyWrite] at hp
    rw [same_link hinv (List.mem_filter.1 hp).1 hq hs]
  | Resolve x =>
    obtain ⟨q', hq', -, n, -, hws⟩ := post_of_ok (resolve_spec s x) h ws r rfl
    obtain ⟨hm, -⟩ := findLink_mem hq'
    exact hput _ hws (fun q hq he => by rw [same_link hinv hq hm he])
  | ListMine =>
    have hws := (post_of_ok (list_mine_spec a.user s) h ws r rfl).1
    intro q hq p hp hs
    rw [hws] at hp
    simp only [applyAll, List.foldl_nil] at hp
    rw [same_link hinv hp hq hs]

/-! ## Listing (LIST-01) -/

/-- `ListMine` replies with exactly the caller's links. -/
theorem list_mine_exact (a : Principal) (s : Snapshot) ws r
    (h : transition a s .ListMine = .ok (.Ok (ws, r))) :
    ∃ v : alloc.vec.Vec Link, r = .Links v ∧
      v.val = (Snapshot.toSt s).links.filter (fun l => l.owner = a.user) :=
  (post_of_ok (list_mine_spec a.user s) h ws r rfl).2

end h5i_app_shortener_kernel.Theorems
