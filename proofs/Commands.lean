import Spec
/-!
# What each command does

Specs for the helpers, then one lemma per command: the writes it makes when
it succeeds. `Theorems.lean` uses only these lemmas.
-/
open Aeneas Aeneas.Std Result h5i_app_shortener_kernel h5i_app_shortener_kernel.Spec H5iAppLib

-- `step*` specs for every `==` and `clone` the kernel derives.
h5i_derive_all

namespace h5i_app_shortener_kernel.Commands

attribute [simp] u64_val_eq

/-! ## `http://` and `https://`, byte by byte -/

theorem take7 (l : List U8) (h : 7 ≤ l.length) :
    l.take 7 = [l[0], l[1], l[2], l[3], l[4], l[5], l[6]] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, rest⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | (simp only [List.length_cons, List.length_nil] at h; omega)

theorem take8 (l : List U8) (h : 8 ≤ l.length) :
    l.take 8 = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | (simp only [List.length_cons, List.length_nil] at h; omega)

/-- Starting with `http://` is the seven byte checks `is_http` makes. -/
theorem http_iff (l : List U8) : http <+: l ↔ ∃ h : 7 ≤ l.length,
    l[0].val = 104 ∧ l[1].val = 116 ∧ l[2].val = 116 ∧ l[3].val = 112 ∧
    l[4].val = 58 ∧ l[5].val = 47 ∧ l[6].val = 47 := by
  rw [prefix_iff_take]
  by_cases h : 7 ≤ l.length
  · simp only [http, List.length_cons, List.length_nil, h, take7 l h, exists_true_left, true_and,
      List.cons.injEq, u8_eq_iff, and_true]; simp
  · simp [http, h]

theorem https_iff (l : List U8) : https <+: l ↔ ∃ h : 8 ≤ l.length,
    l[0].val = 104 ∧ l[1].val = 116 ∧ l[2].val = 116 ∧ l[3].val = 112 ∧
    l[4].val = 115 ∧ l[5].val = 58 ∧ l[6].val = 47 ∧ l[7].val = 47 := by
  rw [prefix_iff_take]
  by_cases h : 8 ≤ l.length
  · simp only [https, List.length_cons, List.length_nil, h, take8 l h, exists_true_left, true_and,
      List.cons.injEq, u8_eq_iff, and_true]; simp
  · simp [https, h]

/-! ## Helpers -/

@[step] theorem one_spec (w : Write) : one w ⦃ v => v.val = [w] ⦄ := by
  unfold one; step*

@[step] theorem slug_ok_spec (t : alloc.vec.Vec U8) : slug_ok t ⦃ b => b = true ↔ slugOk t.val ⦄ := by
  unfold slug_ok slugOk
  step*
  all_goals (simp only [MAX_SLUG] at *; simp_all; try scalar_tac)

@[step] theorem is_http_spec (t : alloc.vec.Vec U8) :
    is_http t ⦃ b => b = true ↔ (http <+: t.val ∨ https <+: t.val) ⦄ := by
  unfold is_http
  step*
  all_goals (try have : 7 ≤ t.val.length := by scalar_tac)
  all_goals (try have : 8 ≤ t.val.length := by scalar_tac)
  all_goals simp only [http_iff, https_iff]
  all_goals simp_all [u8_eq_iff]
  all_goals try scalar_tac

@[step] theorem target_ok_spec (t : alloc.vec.Vec U8) : target_ok t ⦃ b => b = true ↔ targetOk t.val ⦄ := by
  unfold target_ok targetOk
  step*
  all_goals (simp only [MAX_TARGET] at *; simp_all; try scalar_tac)

@[step] theorem find_link_spec (ls : alloc.vec.Vec Link) (slug : alloc.vec.Vec U8) :
    find_link ls slug ⦃ o => o = ls.val.find? (fun l => l.slug = slug) ⦄ := by
  unfold find_link find_link_loop
  apply WP.spec_mono (loop_search ls.val (fun l => decide (l.slug = slug)) (fun o : Option Link => o)
    (fun _ l => some l) none _ ?_ 0#usize (by simp))
  · intro r hr; rw [search_find _ _ _ hr]
  · intro j hj; unfold find_link_loop.body; h5i_step

@[step] theorem is_taken_spec (ls : alloc.vec.Vec Link) (slug : alloc.vec.Vec U8) :
    is_taken ls slug ⦃ b => b = true ↔ ∃ l ∈ ls.val, l.slug = slug ⦄ := by
  unfold is_taken is_taken_loop
  apply WP.spec_mono (loop_search ls.val (fun l => decide (l.slug = slug)) (fun b : Bool => b)
    (fun _ _ => true) false _ ?_ 0#usize (by simp))
  · intro r hr
    rw [hr, searchFrom_const]
    simp
  · intro j hj; unfold is_taken_loop.body; h5i_step

@[step] theorem list_mine_loop_spec (u : U64) (s : Snapshot) :
    list_mine_loop u s (alloc.vec.Vec.new Link) 0#usize
      ⦃ v => v.val = s.links.val.filter (fun l => l.owner = u) ⦄ := by
  unfold list_mine_loop
  apply WP.spec_mono (loop_fold s.links.val (fun w : alloc.vec.Vec Link => w.val)
    (fun acc x => if x.owner = u then acc ++ [x] else acc)
    (fun w j => w.length ≤ j) (fun x => list_mine_loop.body u s x.1 x.2) ?_ _ 0#usize (by simp) (by simp))
  · intro r hr; rw [hr]; simpa using foldl_filter (fun x => decide (x.owner = u)) s.links.val []
  · intro o j hj ho
    have := s.links.len_ineq
    unfold list_mine_loop.body
    step* <;> (repeat' (first | step | split | simp only [bind_ok] at *)) <;>
      (try simp only [FoldStep]) <;> (try simp_all) <;> scalar_tac

/-! ## Generated slugs: 1 to 13 base-36 digits -/

@[step] theorem digit_spec (d : U64) (h : d.val < 36) : digit d ⦃ _ => True ⦄ := by
  unfold digit
  step*

/-- One more digit: the length stays at most 13, and the bound carries over. -/
theorem step_bound (m k : Nat) (hm : 0 < m) (h : m * 36 ^ k < 36 ^ 13) :
    k + 1 ≤ 13 ∧ (m / 36) * 36 ^ (k + 1) < 36 ^ 13 := by
  constructor
  · have h' : 36 ^ k < 36 ^ 13 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hm) h
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 36)).1 h'
    omega
  · calc (m / 36) * 36 ^ (k + 1) = (m / 36 * 36) * 36 ^ k := by ring
      _ ≤ m * 36 ^ k := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m 36)
      _ < 36 ^ 13 := h

/-- The first loop pushes one digit per step while `n > 0`. `n` shrinks, so it
stops, and `n * 36 ^ length < 36 ^ 13` keeps the length at most 13. -/
theorem encode_slug_loop0_spec (rev : alloc.vec.Vec U8) (n : U64)
    (h1 : 1 ≤ rev.length) (h2 : n.val * 36 ^ rev.length < 36 ^ 13) (h3 : rev.length ≤ 13) :
    encode_slug_loop0 rev n ⦃ v => 1 ≤ v.length ∧ v.length ≤ 13 ⦄ := by
  unfold encode_slug_loop0
  apply loop.spec_decr_nat (measure := fun (x : alloc.vec.Vec U8 × U64) => x.2.val)
    (inv := fun x => 1 ≤ x.1.length ∧ x.2.val * 36 ^ x.1.length < 36 ^ 13 ∧ x.1.length ≤ 13)
  · rintro ⟨r, m⟩ ⟨hr1, hr2, hr3⟩
    simp only at hr1 hr2 hr3
    unfold encode_slug_loop0.body
    have hb := step_bound m.val r.length
    step*
    have hm : 0 < m.val := by scalar_tac
    obtain ⟨hk, hlt⟩ := hb hm hr2
    have hl : rev1.length = r.length + 1 := by simp [rev1_post]
    rw [hl, n1_post]
    exact ⟨by omega, hlt, hk, by omega⟩
  · exact ⟨h1, h2, h3⟩

/-- The second loop copies `rev` backwards: the result is as long as `rev`. -/
theorem encode_slug_loop1_spec (rev out : alloc.vec.Vec U8) (i : Usize)
    (h1 : i.val ≤ rev.length) (h2 : out.length + i.val = rev.length) :
    encode_slug_loop1 rev out i ⦃ v => v.length = rev.length ⦄ := by
  unfold encode_slug_loop1
  apply loop.spec_decr_nat (measure := fun (x : alloc.vec.Vec U8 × Usize) => x.2.val)
    (inv := fun x => x.2.val ≤ rev.length ∧ x.1.length + x.2.val = rev.length)
  · rintro ⟨o, j⟩ ⟨hj1, hj2⟩
    simp only at hj1 hj2
    unfold encode_slug_loop1.body
    step*
    have hl : out1.length = o.length + 1 := by simp [out1_post]
    rw [hl]
    exact ⟨by omega, by omega, by omega⟩
  · exact ⟨h1, h2⟩

/-- A generated slug has 1 to 13 bytes, so it is always a valid slug. -/
theorem encode_slug_spec (seed : U64) : encode_slug seed ⦃ v => 1 ≤ v.length ∧ v.length ≤ 13 ⦄ := by
  unfold encode_slug
  step*
  have hr : rev.length = 1 := by simp [rev_post]
  have hn : n.val * 36 ^ rev.length < 36 ^ 13 := by
    have : seed.val ≤ 18446744073709551615 := by scalar_tac
    rw [hr, n_post]; norm_num; omega
  step with encode_slug_loop0_spec rev n (by omega) hn (by omega) as ⟨rev1, hv1, hv2⟩
  step with encode_slug_loop1_spec rev1 (alloc.vec.Vec.new U8) rev1.len (by simp) (by simp) as ⟨v, hv⟩
  omega

/-- Below the maximum, one more click fits. -/
theorem succ_le_max (x : U64) (h : ¬x = core.num.U64.MAX) : x.val + 1 ≤ U64.max := by
  have hv : x.val ≠ core.num.U64.MAX.val := fun e => h ((u64_val_eq _ _).1 e)
  rw [u64_max_val] at hv
  have := x.hBounds
  simp only [U64.max_eq]; scalar_tac

theorem bump_max (x : U64) (h : x = core.num.U64.MAX) : core.num.U64.MAX.val = bump x.val := by
  subst h; simp only [bump, u64_max_val, U64.max_eq]; omega

theorem bump_succ (x c : U64) (h : ¬x = core.num.U64.MAX) (hc : c.val = x.val + 1) :
    c.val = bump x.val := by
  have := succ_le_max x h
  simp only [bump]; omega

/-- `findLink` on the state is the kernel's lookup. -/
theorem findLink_toSt (s : Snapshot) (slug : alloc.vec.Vec U8) :
    findLink (Snapshot.toSt s) slug = s.links.val.find? (fun l => l.slug = slug) := rfl

/-! ## Commands

What a successful run writes, and which facts made it succeed. Refusals write
nothing. -/

/-- A new link under a free, valid slug, owned by the caller, with no clicks. -/
theorem put_new_spec (u : U64) (s : Snapshot) (slug t : alloc.vec.Vec U8) :
    put_new u s slug t ⦃ r => ∀ ws rep, r = .Ok (ws, rep) →
      slugOk slug.val ∧ targetOk t.val ∧ findLink (Snapshot.toSt s) slug = none ∧
        ws.val = [.PutLink ⟨slug, u, t, 0#u64⟩] ⦄ := by
  unfold put_new
  step*
  intro ws rep h; obtain ⟨rfl, rfl⟩ := ok_inj h
  rw [v_post, v1_post] at v2_post
  refine ⟨b_post.1 ‹_›, b1_post.1 ‹_›, ?_, v2_post⟩
  rw [findLink_toSt, List.find?_eq_none]
  intro l hl he
  exact ‹¬b2 = true› (b2_post.2 ⟨l, hl, by simpa using he⟩)

theorem shorten_spec (u : U64) (s : Snapshot) (slug t : alloc.vec.Vec U8) :
    shorten u s slug t ⦃ r => ∀ ws rep, r = .Ok (ws, rep) →
      slugOk slug.val ∧ targetOk t.val ∧ findLink (Snapshot.toSt s) slug = none ∧
        ws.val = [.PutLink ⟨slug, u, t, 0#u64⟩] ⦄ := by
  unfold shorten
  simp only [u8vec_clone, bind_ok]
  exact put_new_spec u s slug t

/-- A generated slug goes through the same checks: whatever `encode_slug`
returns, an accepted command made a valid, free slug. -/
theorem shorten_generated_ok (u : U64) (s : Snapshot) (seed : U64) (t : alloc.vec.Vec U8)
    {ws : alloc.vec.Vec Write} {rep : Reply}
    (h : shorten_generated u s seed t = ok (.Ok (ws, rep))) :
    ∃ slug : alloc.vec.Vec U8, slugOk slug.val ∧ targetOk t.val ∧
      findLink (Snapshot.toSt s) slug = none ∧ ws.val = [.PutLink ⟨slug, u, t, 0#u64⟩] := by
  unfold shorten_generated at h
  obtain ⟨slug, -, hp⟩ := bind_eq_ok.1 h
  exact ⟨slug, post_of_ok (put_new_spec u s slug t) hp ws rep rfl⟩

/-- With a valid slug, `put_new` never refuses with `BadSlug`. -/
theorem put_new_slug_ok (u : U64) (s : Snapshot) (slug t : alloc.vec.Vec U8) (hs : slugOk slug.val) :
    put_new u s slug t ⦃ r => r ≠ .Err .BadSlug ⦄ := by
  unfold put_new
  step*

/-- `ShortenGenerated` never crashes, and never refuses with `BadSlug`: the
slug it makes is always valid. -/
theorem shorten_generated_spec (u : U64) (s : Snapshot) (seed : U64) (t : alloc.vec.Vec U8) :
    shorten_generated u s seed t ⦃ r => r ≠ .Err .BadSlug ⦄ := by
  unfold shorten_generated
  step with encode_slug_spec seed as ⟨v, hv1, hv2⟩
  exact put_new_slug_ok u s v t ⟨by simp at hv1; omega, by simp at hv2; omega⟩

/-- The owner points an existing link somewhere else; owner and clicks stay. -/
theorem retarget_spec (u : U64) (s : Snapshot) (slug t : alloc.vec.Vec U8) :
    retarget u s slug t ⦃ r => ∀ ws rep, r = .Ok (ws, rep) → targetOk t.val ∧
      ∃ q, findLink (Snapshot.toSt s) slug = some q ∧ q.owner = u ∧
        ws.val = [.PutLink ⟨slug, q.owner, t, q.clicks⟩] ⦄ := by
  unfold retarget
  step*
  intro ws rep h; obtain ⟨rfl, rfl⟩ := ok_inj h
  refine ⟨b_post.1 ‹_›, l, by rw [findLink_toSt, ← o_post]; exact ‹o = some l›,
    by simpa using ‹¬(l.owner != u) = true›, ?_⟩
  simp [v2_post, v_post, v1_post]

/-- The owner removes an existing link. -/
theorem delete_spec (u : U64) (s : Snapshot) (slug : alloc.vec.Vec U8) :
    delete u s slug ⦃ r => ∀ ws rep, r = .Ok (ws, rep) →
      (∃ q, findLink (Snapshot.toSt s) slug = some q ∧ q.owner = u) ∧
        ws.val = [.DelLink slug] ⦄ := by
  unfold delete
  step*
  intro ws rep h; obtain ⟨rfl, rfl⟩ := ok_inj h
  rw [v_post] at v1_post
  exact ⟨⟨l, by rw [findLink_toSt, ← o_post]; exact ‹o = some l›, ‹l.owner = u›⟩, v1_post⟩

/-- Anyone follows an existing link: its target is the reply, and its click
count goes up by one, stopping at the maximum. -/
theorem resolve_spec (s : Snapshot) (slug : alloc.vec.Vec U8) :
    resolve s slug ⦃ r => ∀ ws rep, r = .Ok (ws, rep) →
      ∃ q, findLink (Snapshot.toSt s) slug = some q ∧ rep = .Target q.target ∧
        ∃ c : U64, c.val = bump q.clicks.val ∧ ws.val = [.PutLink { q with clicks := c }] ⦄ := by
  unfold resolve
  h5i_steps
  case hmax => exact succ_le_max _ ‹_›
  all_goals
    intro ws rep h; obtain ⟨rfl, rfl⟩ := ok_inj h
    refine ⟨l, by rw [findLink_toSt, ← o_post]; exact ‹o = some l›, by rw [target_post], _, ?_, v_post⟩
  · exact bump_max _ ‹_›
  · exact bump_succ _ _ ‹_› clicks_post

/-- What `Resolve` replies: the link's target, or `NotFound` when there is no
link with that slug. -/
theorem resolve_reply_spec (s : Snapshot) (slug : alloc.vec.Vec U8) :
    resolve s slug ⦃ r => (findLink (Snapshot.toSt s) slug = none → r = .Err .NotFound) ∧
      ∀ q, findLink (Snapshot.toSt s) slug = some q → ∃ ws, r = .Ok (ws, .Target q.target) ⦄ := by
  unfold resolve
  h5i_steps
  case hmax => exact succ_le_max _ ‹_›
  all_goals (rw [findLink_toSt, ← o_post]; clear o_post; simp_all)

/-- The caller's links, in table order; nothing is written. -/
theorem list_mine_spec (u : U64) (s : Snapshot) :
    list_mine u s ⦃ r => ∀ ws rep, r = .Ok (ws, rep) → ws.val = [] ∧
      ∃ v : alloc.vec.Vec Link, rep = .Links v ∧ v.val = s.links.val.filter (fun l => l.owner = u) ⦄ := by
  unfold list_mine
  step*

end h5i_app_shortener_kernel.Commands
