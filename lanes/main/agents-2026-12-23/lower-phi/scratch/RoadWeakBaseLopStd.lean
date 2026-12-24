import RoadWeakBaseLopNot
import LogicUnity.CrossRepo.RoadWeakBaseLoeStd
import LogicUnity.CrossRepo.PointerCoverTypeNode

/-!
# WEAK BASE: on ℕ the notations with the ternary Veblen function have the order type φ(1,0,0,0), those with the binary function Γ₀

* `ev`: the ordinal of a notation, ev(φ(a,b,c) + r) = φ(ev a, ev b, ev c) + ev r; `tri a b c` is φ(a,b,c) of the library.
* `cV_ev`: on normal forms the comparison is the comparison of the ordinals. `ev_lt_gate`, `ev_ex`: the values are exactly the ordinals below φ(1,0,0,0); with `Z1` exactly those below Γ₀ (`ev_lt_gam`, `zo_of_lt`).
* **`phi_type`**, **`gam_type`**: the order types.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std.Lop
open LogicUnity.CrossRepo.WeakBase Ordinal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration (root tier tri gate root_normal root_pos tier_normal tier_pos tri_normal gate_normal tier_zero tri_zero tri_base ternary quaternary tri_tier gate_data tier_fixes gate_fixes)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec Diag FixAll sec_fix mem_range_sec range_sec_mono range_sec_base diag_eq_self_iff le_diag sec_zero_coef)
open scoped Ordinal

set_option autoImplicit false

private abbrev K := Ordinal.{0}

/-! ### The function φ(a,b,c) -/

variable {a b c a' b' c' x : K}

theorem tri_mono (a b : K) : StrictMono (tri a b) := (tri_normal a b).strictMono
theorem c_le (a b c : K) : c ≤ tri a b c := (tri_mono a b).le_apply
theorem b_le (a b c : K) : b ≤ tri a b c := (le_diag 0 (tier_normal a) (tier_pos a) b).trans ((tri_mono a b).monotone zero_le)
theorem tri_root (a b c : K) : ∃ y : K, tri a b c = (ω : K) ^ y := by
  obtain ⟨y, h⟩ := range_sec_base 1 root_normal root_pos (tri_tier a b c); exact ⟨y, h.symm⟩
theorem tri_pos (a b c : K) : 0 < tri a b c := by obtain ⟨y, h⟩ := tri_root a b c; rw [h]; exact opow_pos _ omega0_pos
theorem tri_add (a b c : K) : IsPrincipal (· + ·) (tri a b c) := by obtain ⟨y, h⟩ := tri_root a b c; rw [h]; exact isPrincipal_add_omega0_opow _
/-- Values with a larger first argument are fixed. -/
theorem fix_a (h : a < a') : FixAll 1 (tier a) (tri a' b' c') := sec_fix 1 root_normal root_pos h (tri_tier a' b' c')
theorem fix_b (h : b < b') : tri a b (tri a b' c') = tri a b' c' := (sec_fix 0 (tier_normal a) (tier_pos a) h ⟨c', rfl⟩).1

open Classical in
/-- The case a < a' of the comparison. -/
theorem cmp_a (h : a < a') : (sel (cmp b (tri a' b' c')) (cmp c (tri a' b' c')) (if c = 0 then .eq else .gt) .gt : Ordering).Compares (tri a b c) (tri a' b' c') := by
  have f := fix_a (b' := b') (c' := c') h
  generalize tri a' b' c' = X at f ⊢
  rcases lt_trichotomy b X with l | rfl | l
  · have e : tri a b X = X := tier_fixes f l
    rw [cmp_eq_lt_iff _ _ |>.mpr l, sel_lt]
    rcases lt_trichotomy c X with k | rfl | k
    · rw [cmp_eq_lt_iff _ _ |>.mpr k]; exact (tri_mono a b k).trans_eq e
    · rw [cmp_eq_eq_iff _ _ |>.mpr rfl]; exact e
    · rw [cmp_eq_gt_iff _ _ |>.mpr k]; exact k.trans_le (c_le _ _ _)
  · have e : tri a b 0 = b := f.2 0 zero_lt_one
    rw [cmp_eq_eq_iff _ _ |>.mpr rfl, sel_eq]
    split_ifs with c0
    · rw [c0]; exact e
    · exact (e.symm.trans_lt (tri_mono a b (pos_iff_ne_zero.mpr c0)) : b < _)
  · rw [cmp_eq_gt_iff _ _ |>.mpr l]; exact l.trans_le (b_le _ _ _)
/-- The case a = a', b < b'. -/
theorem cmp_b (h : b < b') : (cmp c (tri a b' c')).Compares (tri a b c) (tri a b' c') := by
  have e := fix_b (a := a) (c' := c') h
  rcases lt_trichotomy c (tri a b' c') with k | k | k
  · rw [cmp_eq_lt_iff _ _ |>.mpr k]; exact (tri_mono a b k).trans_eq e
  · rw [cmp_eq_eq_iff _ _ |>.mpr k]; change tri a b c = _; rw [k, e]
  · rw [cmp_eq_gt_iff _ _ |>.mpr k]; exact k.trans_le (c_le _ _ _)
theorem Cmp.swap {r : Ordering} (h : r.Compares a b) : r.swap.Compares b a := Ordering.compares_swap.mpr h
open Classical in
/-- **The clauses compare the values.** -/
theorem cmp_tri (a b c a' b' c' : K) :
    (sel (cmp a a') (sel (cmp b (tri a' b' c')) (cmp c (tri a' b' c')) (if c = 0 then .eq else .gt) .gt)
      (sel (cmp b b') (cmp c (tri a' b' c')) (cmp c c') (cmp c' (tri a b c)).swap)
      (sel (cmp b' (tri a b c)) (cmp c' (tri a b c)) (if c' = 0 then .eq else .gt) .gt).swap : Ordering).Compares (tri a b c) (tri a' b' c') := by
  rcases lt_trichotomy a a' with h | rfl | h
  · rw [cmp_eq_lt_iff _ _ |>.mpr h]; exact cmp_a h
  · rw [cmp_eq_eq_iff _ _ |>.mpr rfl, sel_eq]
    rcases lt_trichotomy b b' with k | rfl | k
    · rw [cmp_eq_lt_iff _ _ |>.mpr k]; exact cmp_b k
    · rw [cmp_eq_eq_iff _ _ |>.mpr rfl, sel_eq]
      rcases lt_trichotomy c c' with l | rfl | l
      · rw [cmp_eq_lt_iff _ _ |>.mpr l]; exact tri_mono _ _ l
      · rw [cmp_eq_eq_iff _ _ |>.mpr rfl]; exact rfl
      · rw [cmp_eq_gt_iff _ _ |>.mpr l]; exact tri_mono _ _ l
    · rw [cmp_eq_gt_iff _ _ |>.mpr k]; exact Cmp.swap (cmp_b k)
  · rw [cmp_eq_gt_iff _ _ |>.mpr h]; exact Cmp.swap (cmp_a h)

/-- φ(1,0,0,0). -/
noncomputable def top : K := gate 0
theorem top_eq : top = FiniteArityVeblen.V root [1, 0, 0] 0 := by rw [top, quaternary]
theorem top_range : top ∈ Set.range gate := ⟨0, rfl⟩
theorem tri_lt_top (h : a < top) (k : b < top) (l : c < top) : tri a b c < top := (tri_mono a b l).trans_eq (gate_fixes top_range h k)
theorem top_add : IsPrincipal (· + ·) top := by
  have e : ω ^ top = top := (gate_data top_range).1
  rw [← e]; exact isPrincipal_add_omega0_opow _

/-- The least index at which a decreasing chain of ranges loses x is a successor. -/
theorem least_loss (p : K) {f : K → K} (hn : Order.IsNormal f) (hp : 0 < f 0) (h : x ∈ Set.range f) (k : x ∉ Set.range (Sec p f (x + 1))) :
    ∃ d ≤ x, x ∈ Set.range (Sec p f d) ∧ ¬ FixAll p (Sec p f d) x := by
  classical
  have ne : {d : K | ¬ FixAll p (Sec p f d) x}.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    refine k ((mem_range_sec p hn hp (Order.succ_ne_bot x)).mpr fun d _ => ?_)
    by_contra n; exact (Set.eq_empty_iff_forall_notMem.mp e d) n
  let d := WellFounded.min (wellFounded_lt (α := K)) _ ne
  have m : ¬ FixAll p (Sec p f d) x := WellFounded.min_mem _ _ ne
  have l (e : K) (h : e < d) : FixAll p (Sec p f e) x := by by_contra n; exact WellFounded.not_lt_min _ _ n h
  have r : x ∈ Set.range (Sec p f d) := by
    rcases eq_or_ne d 0 with d0 | d0
    · rw [d0, sec_zero_coef]; exact h
    · exact (mem_range_sec p hn hp d0).mpr l
  refine ⟨d, not_lt.mp fun n => k ?_, r, m⟩
  exact (mem_range_sec p hn hp (Order.succ_ne_bot x)).mpr fun e he => l e ((Order.lt_succ_iff.mp he).trans_lt n)
theorem no_top (p : K) {f : K → K} (hn : Order.IsNormal f) (hp : 0 < f 0) : x ∉ Set.range (Sec p f (x + 1)) := by
  rintro ⟨y, e⟩
  have := (le_diag p hn hp (x + 1)).trans ((TransfiniteVeblenCodeSem.sec_normal p hn hp (x + 1)).strictMono.monotone (zero_le (a := y)))
  rw [e] at this; exact absurd this (not_le.mpr (lt_add_one x))

/-- **Every power of ω below φ(1,0,0,0) is φ(a,b,c) with smaller a, b, c.** -/
theorem tri_ex (h : x < top) (k : x ∈ Set.range root) : ∃ a < x, ∃ b < x, ∃ c < x, tri a b c = x := by
  obtain ⟨a, la, ra, na⟩ := least_loss 1 root_normal root_pos k (no_top 1 root_normal root_pos)
  have pa := la.lt_of_ne fun e => by
    subst e
    -- x would be fixed by all φ(a,·,·) with a < x, so x is a value of φ(1,0,0,·)
    refine absurd h (not_lt.mpr ?_)
    have g : a ∈ Set.range gate := by
      refine (mem_range_sec 2 root_normal root_pos one_ne_zero).mpr fun d d1 => ?_
      rw [Order.lt_one_iff.mp d1, sec_zero_coef]
      have a0 : 0 < a := by obtain ⟨y, e⟩ := k; rw [← e]; exact opow_pos _ omega0_pos
      have t := sec_fix 1 root_normal root_pos a0 ra
      rw [sec_zero_coef] at t
      refine ⟨t.1, fun q hq => ?_⟩
      rcases lt_or_ge q 1 with q1 | q1
      · exact t.2 q q1
      · have : q = 1 := le_antisymm (Order.lt_succ_iff.mp (by rwa [show Order.succ (1 : K) = 2 from one_add_one_eq_two])) q1
        rw [this]; exact (diag_eq_self_iff 1 root_normal root_pos a0).mpr ra
    obtain ⟨y, e⟩ := g
    rw [← e]; exact gate_normal.strictMono.monotone zero_le
  obtain ⟨b, lb, rb, nb⟩ := least_loss 0 (tier_normal a) (tier_pos a) ra (no_top 0 (tier_normal a) (tier_pos a))
  have x0 : 0 < x := by obtain ⟨y, e⟩ := k; rw [← e]; exact opow_pos _ omega0_pos
  have pb := lb.lt_of_ne fun e => by
    subst e
    have t := sec_fix 0 (tier_normal a) (tier_pos a) x0 rb
    rw [sec_zero_coef] at t
    refine na ⟨t.1, fun q hq => ?_⟩
    rw [Order.lt_one_iff.mp hq]; exact (diag_eq_self_iff 0 (tier_normal a) (tier_pos a) x0).mpr rb
  obtain ⟨c, e⟩ := rb
  refine ⟨a, pa, b, pb, c, (((tri_mono a b).le_apply).trans_eq e).lt_of_ne fun h => nb ⟨by rw [h] at e; exact e, fun q hq => absurd hq (not_lt.mpr zero_le)⟩, e⟩

/-! ### The value of a notation -/

/-- **The ordinal of a notation.** -/
noncomputable def ev (x : standard.N) : K := if h : x = 0 then 0 else
  have := a1_lt h; have := a2_lt h; have := a3_lt h; have := tl_lt h
  tri (ev (a1 x)) (ev (a2 x)) (ev (a3 x)) + ev (tl x)
termination_by (show ℕ from x)
/-- The value of the first term. -/
noncomputable def pv (x : standard.N) : K := tri (ev (a1 x)) (ev (a2 x)) (ev (a3 x))
theorem ev_zero : ev 0 = 0 := by rw [ev, dif_pos rfl]
theorem ev_ne {x : standard.N} (h : x ≠ 0) : ev x = pv x + ev (tl x) := by rw [ev, dif_neg h, pv]
theorem ev_pt (x : standard.N) : ev (pt x) = pv x := by rw [ev_ne (pt_ne _), tl_pt, ev_zero, add_zero, pv, a1_pt, a2_pt, a3_pt, pv]
theorem ev_tv (a b c r : standard.N) : ev (tv a b c r) = tri (ev a) (ev b) (ev c) + ev r := by rw [ev_ne (tv_ne _ _ _ _), pv]; simp
theorem ev_eq_zero {x : standard.N} : ev x = 0 ↔ x = 0 := ⟨fun h => by
  by_contra k; rw [ev_ne k] at h; exact absurd h ((tri_pos _ _ _).trans_le le_self_add).ne', fun h => by rw [h, ev_zero]⟩
theorem pv_le {x : standard.N} (h : x ≠ 0) : pv x ≤ ev x := by rw [ev_ne h]; exact le_self_add

/-- Sums that are sorted by value, hereditarily. -/
inductive SS : standard.N → Prop
  | z : SS 0
  | t {x : standard.N} : x ≠ 0 → SS (a1 x) → SS (a2 x) → SS (a3 x) → SS (tl x) → (tl x = 0 ∨ pv (tl x) ≤ pv x) → SS x
theorem SS.inv {x : standard.N} (h : SS x) (k : x ≠ 0) : SS (a1 x) ∧ SS (a2 x) ∧ SS (a3 x) ∧ SS (tl x) ∧ (tl x = 0 ∨ pv (tl x) ≤ pv x) := by
  cases h with
  | z => exact absurd rfl k
  | t _ a b c d e => exact ⟨a, b, c, d, e⟩
theorem SS.pt {x : standard.N} (h : SS x) (k : x ≠ 0) : SS (pt x) := by
  obtain ⟨a, b, c, -, -⟩ := h.inv k
  exact .t (pt_ne _) (by rwa [a1_pt]) (by rwa [a2_pt]) (by rwa [a3_pt]) (by rw [tl_pt]; exact .z) (.inl (tl_pt _))
/-- The sum stays below each additive principal number above its first term. -/
theorem SS.lt_prin {x : standard.N} (h : SS x) : ∀ Q : K, IsPrincipal (· + ·) Q → 0 < Q → (x = 0 ∨ pv x < Q) → ev x < Q := by
  induction h with
  | z => intro Q _ q _; rwa [ev_zero]
  | @t x x0 _ _ _ _ s _ _ _ ih =>
    intro Q p q l
    have l := l.resolve_left x0
    rw [ev_ne x0]; exact p l (ih Q p q (s.imp id fun s => s.trans_lt l))

theorem Cmp.cmp {r : Ordering} {a b : K} (h : r.Compares a b) : r = _root_.cmp a b := by
  cases r
  · exact ((cmp_eq_lt_iff _ _).mpr h).symm
  · exact ((cmp_eq_eq_iff _ _).mpr h).symm
  · exact ((cmp_eq_gt_iff _ _).mpr h).symm
open Classical in
/-- **On sorted sums the comparison is that of the values.** -/
theorem cV_val : ∀ N : ℕ, ∀ x y : standard.N, (show ℕ from x + y) < N → SS x → SS y → cV x y = cmp (ev x) (ev y)
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, x, y, h, hx, hy => by
    have ih (a b : standard.N) (l : a + b < x + y) (k : SS a) (m : SS b) : cV a b = cmp (ev a) (ev b) := cV_val N a b (Nat.lt_of_lt_of_le (show (show ℕ from a + b) < (show ℕ from x + y) from l) (Nat.le_of_lt_succ h)) k m
    rw [cV_def]
    by_cases x0 : x = 0
    · by_cases y0 : y = 0
      · rw [CV, if_pos x0, if_pos y0, x0, y0]; exact ((cmp_eq_eq_iff _ _).mpr rfl).symm
      · rw [CV, if_pos x0, if_neg y0, x0, ev_zero]; exact ((cmp_eq_lt_iff _ _).mpr (pos_iff_ne_zero.mpr (ev_eq_zero.not.mpr y0))).symm
    by_cases y0 : y = 0
    · rw [CV, if_neg x0, if_pos y0, y0, ev_zero]; exact ((cmp_eq_gt_iff _ _).mpr (pos_iff_ne_zero.mpr (ev_eq_zero.not.mpr x0))).symm
    obtain ⟨x1, x2, x3, x4, xs⟩ := hx.inv x0
    obtain ⟨y1, y2, y3, y4, ys⟩ := hy.inv y0
    have M {a b : standard.N} (l : a < x) (l' : b ≤ y) := ih a b (add_lt_add_of_lt_of_le l l')
    have M' {a b : standard.N} (l : a < y) (l' : b ≤ x) := ih a b (by rw [add_comm x y]; exact add_lt_add_of_lt_of_le l l')
    have t : (TV cV x y).Compares (pv x) (pv y) := by
      have := cmp_tri (ev (a1 x)) (ev (a2 x)) (ev (a3 x)) (ev (a1 y)) (ev (a2 y)) (ev (a3 y))
      simp only [TV, U2, M (a1_lt x0) (a1_lt y0).le x1 y1, M (a2_lt x0) (a2_lt y0).le x2 y2, M (a3_lt x0) (a3_lt y0).le x3 y3, M (a2_lt x0) (pt_le y0) x2 (hy.pt y0), M (a3_lt x0) (pt_le y0) x3 (hy.pt y0),
        M' (a2_lt y0) (pt_le x0) y2 (hx.pt x0), M' (a3_lt y0) (pt_le x0) y3 (hx.pt x0), ev_pt]
      simp only [ev_eq_zero] at this
      exact this
    rw [CV, if_neg x0, if_neg y0, M (tl_lt x0) (tl_lt y0).le x4 y4]
    refine Cmp.cmp ?_
    revert t
    cases TV cV x y <;> intro t
    · exact (hx.lt_prin _ (tri_add _ _ _) (tri_pos _ _ _) (.inr t)).trans_le (pv_le y0)
    · have t : pv x = pv y := t
      rw [sel_eq, ev_ne x0, ev_ne y0, t]
      rcases lt_trichotomy (ev (tl x)) (ev (tl y)) with l | l | l
      · rw [(cmp_eq_lt_iff _ _).mpr l]; exact (add_lt_add_iff_left _).mpr l
      · rw [(cmp_eq_eq_iff _ _).mpr l]; exact congrArg _ l
      · rw [(cmp_eq_gt_iff _ _).mpr l]; exact (add_lt_add_iff_left _).mpr l
    · exact (hy.lt_prin _ (tri_add _ _ _) (tri_pos _ _ _) (.inr t)).trans_le (pv_le x0)
theorem cV_ss {x y : standard.N} (h : SS x) (k : SS y) : cV x y = cmp (ev x) (ev y) := cV_val _ x y (Nat.lt_succ_self _) h k

/-- Normal forms are sorted by value. -/
theorem ss_nfv (x : standard.N) : NFV x → SS x := by
  refine Nat.strong_induction_on (p := fun x : ℕ => NFV (𝔐 := standard) x → SS x) x fun x ih h => ?_
  by_cases x0 : (show standard.N from x) = 0
  · rw [show x = 0 from x0]; exact .z
  obtain ⟨-, ⟨h1, h2, h3, h4⟩, -, s⟩ := (nfv_iff.mp h).resolve_left x0
  have i1 := ih _ (a1_lt x0) h1; have i2 := ih _ (a2_lt x0) h2; have i3 := ih _ (a3_lt x0) h3; have i4 := ih _ (tl_lt x0) h4
  refine .t x0 i1 i2 i3 i4 ?_
  by_cases k : tl (show standard.N from x) = 0
  · exact .inl k
  refine .inr (not_lt.mp fun l => s.resolve_left k ?_)
  have p : SS (pt (show standard.N from x)) := .t (pt_ne _) (by rwa [a1_pt]) (by rwa [a2_pt]) (by rwa [a3_pt]) (by rw [tl_pt]; exact .z) (.inl (tl_pt _))
  rw [cV_ss (i4.pt k) p, ev_pt, ev_pt]; exact (cmp_eq_gt_iff _ _).mpr l
/-- **On normal forms the order is the order of the ordinals.** -/
theorem cV_ev {x y : standard.N} (h : NFV x) (k : NFV y) : cV x y = cmp (ev x) (ev y) := cV_ss (ss_nfv x h) (ss_nfv y k)
theorem vLt_ev {x y : standard.N} (h : NFV x) (k : NFV y) : vLt x y ↔ ev x < ev y := by rw [vLt, cV_ev h k]; exact cmp_eq_lt_iff _ _

theorem ev_lt_top (x : standard.N) : ev x < top := by
  refine Nat.strong_induction_on (p := fun x : ℕ => ev x < top) x fun x ih => ?_
  by_cases x0 : (show standard.N from x) = 0
  · rw [show x = 0 from x0, show ev (0 : ℕ) = 0 from ev_zero]; exact zero_le.trans_lt (tri_lt_top (a := 0) (b := 0) (c := 0) t0 t0 t0)
  rw [ev_ne x0]; exact top_add (tri_lt_top (ih _ (a1_lt x0)) (ih _ (a2_lt x0)) (ih _ (a3_lt x0))) (ih _ (tl_lt x0))
where t0 : (0 : K) < top := by have e : ω ^ top = top := (gate_data top_range).1; rw [← e]; exact opow_pos _ omega0_pos

theorem pt_sub {x : standard.N} (h : NFV x) (x0 : x ≠ 0) : NFV (pt x) := by
  obtain ⟨-, ⟨h1, h2, h3, -⟩, l, -⟩ := (nfv_iff.mp h).resolve_left x0
  rw [show pt x = tv (a1 x) (a2 x) (a3 x) 0 from ?_]
  · refine nfv_tv.mpr ⟨⟨h1, h2, h3, nfv_zero⟩, ?_, .inl rfl⟩
    have e : pt x = tv (a1 x) (a2 x) (a3 x) 0 := by rw [((nfv_iff.mp h).resolve_left x0).1]; simp
    rwa [e] at l
  · rw [((nfv_iff.mp h).resolve_left x0).1]; simp

/-- **Every ordinal below φ(1,0,0,0) has a normal notation.** -/
theorem ev_ex (o : K) : o < top → ∃ x : standard.N, NFV x ∧ ev x = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro h
    by_cases o0 : o = 0
    · exact ⟨0, nfv_zero, by rw [o0, ev_zero]⟩
    have le : ω ^ log ω o ≤ o := opow_log_le_self ω o0
    obtain ⟨k, hk⟩ := lt_omega0.mp (div_opow_log_lt o one_lt_omega0)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
      have := div_opow_log_pos ω o0; rw [hk, z] at this; simp at this
    have l2 : o % ω ^ log ω o < ω ^ log ω o := mod_lt _ (opow_pos _ omega0_pos).ne'
    have eo : o = ω ^ log ω o + (ω ^ log ω o * (m : K) + o % ω ^ log ω o) := by
      conv_lhs => rw [← div_add_mod o (ω ^ log ω o), hk]
      rw [← add_assoc]; congr 1
      rw [show ((m + 1 : ℕ) : K) = 1 + (m : K) by rw [Nat.add_comm]; push_cast; rfl, mul_add, mul_one]
    have lr : ω ^ log ω o * (m : K) + o % ω ^ log ω o < o := by
      conv_rhs => rw [← div_add_mod o (ω ^ log ω o), hk]
      refine ((add_lt_add_iff_left _).mpr l2).trans_le ?_
      rw [show ((m + 1 : ℕ) : K) = (m : K) + 1 by push_cast; rfl, mul_add, mul_one]; exact le_self_add
    obtain ⟨a, la, b, lb, c, lc, e⟩ := tri_ex (le.trans_lt h) ⟨log ω o, rfl⟩
    obtain ⟨A, nA, eA⟩ := ih a (la.trans_le le) ((la.trans_le le).trans h)
    obtain ⟨B, nB, eB⟩ := ih b (lb.trans_le le) ((lb.trans_le le).trans h)
    obtain ⟨C, nC, eC⟩ := ih c (lc.trans_le le) ((lc.trans_le le).trans h)
    obtain ⟨R, nR, eR⟩ := ih _ lr (lr.trans h)
    have v : ev (tv A B C 0) = ω ^ log ω o := by rw [ev_tv, eA, eB, eC, ev_zero, add_zero, e]
    have s0 : SS (tv A B C 0) := .t (tv_ne _ _ _ _) (by rw [a1_tv]; exact ss_nfv _ nA) (by rw [a2_tv]; exact ss_nfv _ nB) (by rw [a3_tv]; exact ss_nfv _ nC) (by rw [tl_tv]; exact .z) (.inl (tl_tv _ _ _ _))
    have q {D : standard.N} {d : K} (n : NFV D) (e : ev D = d) (l : d < ω ^ log ω o) : cV D (tv A B C 0) = .lt := by
      rw [cV_ss (ss_nfv _ n) s0, v, e]; exact (cmp_eq_lt_iff _ _).mpr l
    refine ⟨tv A B C R, nfv_tv.mpr ⟨⟨nA, nB, nC, nR⟩, ⟨q nA eA la, q nB eB lb, q nC eC lc⟩, ?_⟩, by rw [ev_tv, eA, eB, eC, eR, e]; exact eo.symm⟩
    by_cases R0 : R = 0
    · exact .inl R0
    refine .inr ?_
    rw [cV_ss ((ss_nfv _ nR).pt R0) s0, v, ev_pt]
    refine fun g => absurd ((cmp_eq_gt_iff _ _).mp g) (not_lt.mpr ?_)
    obtain ⟨y, hy⟩ := tri_root (ev (a1 R)) (ev (a2 R)) (ev (a3 R))
    have l : ω ^ y ≤ o := by rw [← hy]; exact ((pv_le R0).trans_eq eR).trans lr.le
    rw [pv, hy]; exact opow_le_opow_right omega0_pos (le_log_of_opow_le one_lt_omega0 l)

/-! ### Γ₀ -/

/-- With first argument 0 the function is the binary Veblen function of mathlib. -/
theorem tri_veblen (b c : K) : tri 0 b c = veblen b c := by
  rw [tri, tier_zero]; exact congrFun (TransfiniteVeblenCodeFinite.sec_zero_eq root_normal root_pos b) c
theorem gam_fix : ω ^ (Γ₀ : K) = Γ₀ := by
  have h := veblen_veblen_of_lt (gamma_pos (o := 0)) (0 : K)
  rwa [veblen_gamma_zero, veblen_zero] at h
theorem tier_gam : tier 1 0 = Γ₀ := by
  have e (z : K) : Diag 0 root z = veblen z 0 := congrFun (TransfiniteVeblenCodeFinite.sec_zero_eq root_normal root_pos z) 0
  have f := sec_fix 1 root_normal root_pos zero_lt_one (z := tier 1 0) ⟨0, rfl⟩
  rw [sec_zero_coef] at f
  refine le_antisymm ?_ (gamma_zero_le_of_veblen_le ((e _).symm.trans (f.2 0 zero_lt_one)).le)
  have r : Γ₀ ∈ Set.range (tier 1) := by
    refine (mem_range_sec 1 root_normal root_pos one_ne_zero).mpr fun d d1 => ?_
    rw [Order.lt_one_iff.mp d1, sec_zero_coef]
    refine ⟨gam_fix, fun q hq => ?_⟩
    rw [Order.lt_one_iff.mp hq, e]; exact veblen_gamma_zero 0
  obtain ⟨y, hy⟩ := r
  rw [← hy]; exact (tier_normal 1).strictMono.monotone zero_le
theorem tri_lt_gam (h : b < Γ₀) (k : c < Γ₀) : tri 0 b c < Γ₀ := by
  have f := sec_fix 1 root_normal root_pos zero_lt_one (z := tier 1 0) ⟨0, rfl⟩
  rw [tier_gam] at f
  exact (tri_mono 0 b k).trans_eq (tier_fixes f h)
theorem gam_le_tri (h : a ≠ 0) (b c : K) : Γ₀ ≤ tri a b c := by
  obtain ⟨y, hy⟩ := range_sec_mono 1 root_normal root_pos (Order.one_le_iff_ne_zero.mpr h) (tri_tier a b c)
  rw [← tier_gam, ← hy]; exact (tier_normal 1).strictMono.monotone zero_le
theorem gam_add : IsPrincipal (· + ·) (Γ₀ : K) := by rw [← gam_fix]; exact isPrincipal_add_omega0_opow _
theorem gam_pos : (0 : K) < Γ₀ := by rw [← gam_fix]; exact opow_pos _ omega0_pos
theorem gam_lt_top : Γ₀ < top := by
  rw [← tier_gam, ← tri_zero]
  exact tri_lt_top (by have := tri_lt_top ev_lt_top.t0 ev_lt_top.t0 ev_lt_top.t0; rwa [tri_base, root, opow_zero] at this) (ev_lt_top.t0) (ev_lt_top.t0)
/-- With 0 as the only first argument the values are below Γ₀. -/
theorem ev_lt_gam (x : standard.N) : Z1 x → ev x < Γ₀ := by
  refine Nat.strong_induction_on (p := fun x : ℕ => Z1 (𝔐 := standard) x → ev x < Γ₀) x fun x ih h => ?_
  by_cases x0 : (show standard.N from x) = 0
  · rw [show x = 0 from x0, show ev (0 : ℕ) = 0 from ev_zero]; exact gam_pos
  obtain ⟨e, h2, h3, h4⟩ := (zo_iff.mp h).resolve_left x0
  rw [ev_ne x0, pv, e, ev_zero]; exact gam_add (tri_lt_gam (ih _ (a2_lt x0) h2) (ih _ (a3_lt x0) h3)) (ih _ (tl_lt x0) h4)
/-- A normal notation of an ordinal below Γ₀ has 0 as its only first argument. -/
theorem zo_of_lt (x : standard.N) : NFV x → ev x < Γ₀ → Z1 x := by
  refine Nat.strong_induction_on (p := fun x : ℕ => NFV (𝔐 := standard) x → ev x < Γ₀ → Z1 (𝔐 := standard) x) x fun x ih h l => ?_
  by_cases x0 : (show standard.N from x) = 0
  · exact zo_iff.mpr (.inl x0)
  obtain ⟨-, ⟨h1, h2, h3, h4⟩, ⟨-, l2, l3⟩, -⟩ := (nfv_iff.mp h).resolve_left x0
  have p := pt_sub h x0
  have lp : ev (pt (show standard.N from x)) < Γ₀ := by rw [ev_pt]; exact (pv_le x0).trans_lt l
  refine zo_iff.mpr (.inr ⟨?_, ih _ (a2_lt x0) h2 (((vLt_ev h2 p).mp l2).trans lp), ih _ (a3_lt x0) h3 (((vLt_ev h3 p).mp l3).trans lp), ih _ (tl_lt x0) h4 (lt_of_le_of_lt (by rw [ev_ne x0]; exact le_add_self) l)⟩)
  by_contra k
  rw [ev_pt] at lp
  exact absurd lp (not_lt.mpr (gam_le_tri (ev_eq_zero.not.mpr k) _ _))

/-! ### The order types -/

/-- An order that a function carries onto the ordinals below o has the type o. -/
theorem type_of {A : Type} {r : A → A → Prop} [IsWellOrder A r] {o : K} (f : A → K) (h : ∀ x y, r x y ↔ f x < f y) (l : ∀ x, f x < o) (s : ∀ z < o, ∃ x, f x = z) : type r = o := by
  have inj : Function.Injective f := fun x y e => by
    rcases trichotomous_of r x y with k | k | k
    · exact absurd ((h _ _).mp k) (by rw [e]; exact lt_irrefl _)
    · exact k
    · exact absurd ((h _ _).mp k) (by rw [e]; exact lt_irrefl _)
  let i : r ≃r ((· < ·) : Set.Iio o → Set.Iio o → Prop) := ⟨Equiv.ofBijective (fun x => ⟨f x, l x⟩) ⟨fun x y e => inj (congrArg Subtype.val e), fun ⟨z, hz⟩ => (s z hz).imp fun _ e => Subtype.ext e⟩, (h _ _).symm⟩
  exact (RelIso.ordinalType_congr (i.trans (ToType.mk (o := o)).toRelIsoLT)).trans (type_toType _)
theorem wo_of {A : Type} {r : A → A → Prop} (f : A → K) (i : Function.Injective f) (h : ∀ x y, r x y ↔ f x < f y) : IsWellOrder A r := (⟨⟨f, i⟩, (h _ _).symm⟩ : r ↪r ((· < ·) : K → K → Prop)).isWellOrder
theorem ev_inj {x y : standard.N} (h : NFV x) (k : NFV y) (e : ev x = ev y) : x = y := eq_of_cV h k (by rw [cV_ev h k]; exact (cmp_eq_eq_iff _ _).mpr e)

instance phi_wo : IsWellOrder {x : standard.N // NFV x} fun x y => vLt x.1 y.1 := wo_of (fun x => ev x.1) (fun x y e => Subtype.ext (ev_inj x.2 y.2 e)) fun x y => vLt_ev x.2 y.2
instance gam_wo : IsWellOrder {x : standard.N // NFV x ∧ Z1 x} fun x y => vLt x.1 y.1 := wo_of (fun x => ev x.1) (fun x y e => Subtype.ext (ev_inj x.2.1 y.2.1 e)) fun x y => vLt_ev x.2.1 y.2.1
/-- **The notations of the model ℕ have the order type φ(1,0,0,0).** -/
theorem phi_type : type (fun x y : {x : standard.N // NFV x} => vLt x.1 y.1) = FiniteArityVeblen.V (fun x : K => ω ^ x) [1, 0, 0] 0 :=
  (type_of (o := top) (fun x : {x : standard.N // NFV x} => ev x.1) (fun x y => vLt_ev x.2 y.2) (fun x => ev_lt_top x.1) fun z hz => by obtain ⟨x, n, e⟩ := ev_ex z hz; exact ⟨⟨x, n⟩, e⟩).trans top_eq
/-- **Those with the binary function have the order type Γ₀.** -/
theorem gam_type : type (fun x y : {x : standard.N // NFV x ∧ Z1 x} => vLt x.1 y.1) = Γ₀ :=
  type_of (fun x : {x : standard.N // NFV x ∧ Z1 x} => ev x.1) (fun x y => vLt_ev x.2.1 y.2.1) (fun x => ev_lt_gam x.1 x.2.2) fun z hz => by
    obtain ⟨x, n, e⟩ := ev_ex z (hz.trans gam_lt_top); exact ⟨⟨x, n, zo_of_lt x n (by rwa [e])⟩, e⟩

end LogicUnity.CrossRepo.WeakBase.Std.Lop
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lop.phi_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lop.gam_type
