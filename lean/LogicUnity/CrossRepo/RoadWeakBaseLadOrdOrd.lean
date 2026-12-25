import LogicUnity.CrossRepo.RoadWeakBaseMTypeOrd

/-!
# WEAK BASE, the order types of the ladder, part 1: the ordinals

φ(d,a,b,x) is `Mt.A d a b x` = `FiniteArityVeblen.V (ω ^ ·) [d,a,b] x`, as in `RoadWeakBaseMTypeOrd`.
* `R d a b x`: the ordinal of an expression with the places d, a, b and the sum x. **The shift is made for each d**: 1 + x stands for x if b = 0 and φ(d,a,0,0) = a. `R_gt_a`: so R d a b x is always larger than a.
* `cmp_low`, `cmp_mid`, `cmp_same`: two such values are compared as the comparator compares expressions. `low`: the form with the first part of the expression, also where the first place is only a number.
* `R_lt`, **`R_ex`**: for a bound μ = φ(n,m,B,X), with numbers n, m and B, X < φ(n,m,0,0): values with smaller places are below μ, and each ε number below μ is a value with smaller places.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std.Lad
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal
open LogicUnity.CrossRepo.FiniteArityVeblen
open LogicUnity.CrossRepo.WeakBase.Std.Mt (K F Fn' Fp A A_mono A_pos le_a le_b le_x A_eps fix fix_b' one_add_cmp ne0)
open scoped Ordinal

set_option autoImplicit false

variable {d a b x d' a' b' x' z p B X : K} {n m : ℕ}

/-! ### The value of an expression -/

open Classical in
/-- 1 where φ(d,a,0,0) = a and b = 0, else 0. -/
noncomputable def jj (d a b : K) : K := if b = 0 ∧ A d a 0 0 = a then 1 else 0
open Classical in
noncomputable def R (d a b x : K) : K := if d = 0 ∧ a = 0 ∧ b = 0 then 1 + x else A d a b (jj d a b + x)
theorem R_zero (x : K) : R 0 0 0 x = 1 + x := by rw [R, if_pos ⟨rfl, rfl, rfl⟩]
theorem R_ne (h : ¬ (d = 0 ∧ a = 0 ∧ b = 0)) : R d a b x = A d a b (jj d a b + x) := if_neg h
theorem jj_le : jj d a b ≤ 1 := by unfold jj; split_ifs; exacts [le_rfl, zero_le]
theorem jj_b (h : b ≠ 0) : jj d a b = 0 := if_neg fun k => h k.1
theorem jj_0 (d b : K) : jj d 0 b = 0 := if_neg fun k => (A_pos d 0 0 0).ne' k.2
theorem R_pos : 0 < R d a b x := by
  by_cases h : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h; rw [R_zero]; exact zero_lt_one.trans_le le_self_add
  · rw [R_ne h]; exact A_pos _ _ _ _
theorem R_mono (d a b : K) : StrictMono (R d a b) := fun x y l => by
  by_cases h : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h; rw [R_zero, R_zero]; exact (add_lt_add_iff_left _).mpr l
  · rw [R_ne h, R_ne h]; exact A_mono _ _ _ ((add_lt_add_iff_left _).mpr l)
theorem R_b (h : 0 < b) : b ≤ R d a b x := by rw [R_ne fun k => h.ne' k.2.2]; exact le_b _ _ _ _
/-- **R d a b x is larger than a.** -/
theorem R_gt_a : a < R d a b x := by
  by_cases a0 : a = 0
  · rw [a0]; exact R_pos
  rw [R_ne fun k => a0 k.2.1]
  by_cases b0 : b = 0
  · subst b0
    by_cases c : A d a 0 0 = a
    · rw [jj, if_pos ⟨rfl, c⟩]
      exact c.symm.trans_lt (A_mono d a 0 (zero_lt_one.trans_le le_self_add))
    · exact ((le_a d a 0 0).lt_of_ne (Ne.symm c)).trans_le ((A_mono d a 0).monotone zero_le)
  · refine (le_a d a b _).lt_of_ne fun e => ?_
    have f : A d a 0 a = a := fix (z := a) (d' := d) (a' := a) (b' := b) (.inr ⟨rfl, .inr ⟨rfl, .inl ⟨pos_iff_ne_zero.mpr b0, by simp⟩⟩⟩) e
    exact absurd f ((le_a d a 0 0).trans_lt (A_mono d a 0 (pos_iff_ne_zero.mpr a0))).ne'

/-! ### The comparison -/

/-- The other coordinates decide nothing: only the sum is compared. -/
theorem cmp_dom (h : Dom z [d, a, b] [d', a', b']) (hz : z = A d' a' b' x') (e : ω ^ z = z) (x : K) : cmp (R d a b x) z = cmp x z := by
  by_cases h0 : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0; rw [R_zero]; exact one_add_cmp le_rfl e x
  · rw [R_ne h0]
    conv_lhs => rw [← fix h hz]
    rw [(A_mono d a b).cmp_map_eq]; exact one_add_cmp jj_le e x
theorem R_eps (h : ¬ (d = 0 ∧ a = 0 ∧ b = 0)) : ω ^ R d a b x = R d a b x := by rw [R_ne h]; exact A_eps h _
open Classical in
/-- **Smaller coordinates d, a**, with a below the value on the right. -/
theorem cmp_low (h : d < d' ∨ d = d' ∧ a < a') (l : a < R d' a' b' x') :
    cmp (R d a b x) (R d' a' b' x') = sel (cmp b (R d' a' b' x')) (cmp x (R d' a' b' x')) (if x = 0 then .eq else .gt) .gt := by
  have n : ¬ (d' = 0 ∧ a' = 0 ∧ b' = 0) := ne0 (d := d) (a := a) (b := 0) (h.imp id fun h => ⟨h.1, .inl h.2⟩)
  have e := R_eps (x := x') n
  have hz := R_ne (x := x') n
  generalize R d' a' b' x' = z at l e hz ⊢
  rcases lt_trichotomy b z with k | k | k
  · rw [(cmp_eq_lt_iff _ _).mpr k, sel_lt]
    refine cmp_dom ?_ hz e x
    rcases h with h | ⟨rfl, h⟩
    · exact .inl ⟨h, by simp [l, k]⟩
    · exact .inr ⟨rfl, .inl ⟨h, by simp [k]⟩⟩
  · subst k
    have b0 : b ≠ 0 := fun c => by rw [c, opow_zero] at e; exact one_ne_zero e
    rw [(cmp_eq_eq_iff _ _).mpr rfl, sel_eq, R_ne fun k => b0 k.2.2, jj_b b0, zero_add]
    have f := fix_b' h l hz
    split_ifs with x0
    · rw [x0, f]; exact (cmp_eq_eq_iff _ _).mpr rfl
    · exact (cmp_eq_gt_iff _ _).mpr (f.symm.trans_lt (A_mono _ _ _ (pos_iff_ne_zero.mpr x0)))
  · rw [(cmp_eq_gt_iff _ _).mpr k]; exact (cmp_eq_gt_iff _ _).mpr (k.trans_le (R_b (zero_le.trans_lt k)))
/-- **The same d and a, smaller b.** -/
theorem cmp_mid (h : b < b') : cmp (R d a b x) (R d a b' x') = cmp x (R d a b' x') := by
  have n : ¬ (d = 0 ∧ a = 0 ∧ b' = 0) := ne0 (d := d) (a := a) (b := b) (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩)
  exact cmp_dom (.inr ⟨rfl, .inr ⟨rfl, .inl ⟨h, by simp⟩⟩⟩) (R_ne n) (R_eps n) x
theorem cmp_same : cmp (R d a b x) (R d a b x') = cmp x x' := (R_mono d a b).cmp_map_eq _ _
/-- An ε number is above all natural numbers. -/
theorem nat_lt (e : ω ^ z = z) (k : ℕ) : (k : K) < z := by
  have z0 : z ≠ 0 := fun c => by rw [c, opow_zero] at e; exact one_ne_zero e
  have : ω ≤ z := by rw [← e]; exact left_le_opow _ (pos_iff_ne_zero.mpr z0)
  exact (natCast_lt_omega0 k).trans_le this
open Classical in
/-- **Smaller coordinates, with the first part p of the expression**: the coordinate a is p, or p is the seed and a is a number. -/
theorem low {S : Ordering} (h : d < d' ∨ d = d' ∧ a < a') (c : a = p ∨ p = 0 ∧ ∃ k : ℕ, a = k)
    (hS : ω ^ R d' a' b' x' = R d' a' b' x' → S = sel (cmp b (R d' a' b' x')) (cmp x (R d' a' b' x')) (if x = 0 then .eq else .gt) .gt)
    :
    sel (cmp p (R d' a' b' x')) S .gt .gt = cmp (R d a b x) (R d' a' b' x') := by
  have e : ω ^ R d' a' b' x' = R d' a' b' x' := R_eps (ne0 (d := d) (a := a) (b := 0) (h.imp id fun h => ⟨h.1, .inl h.2⟩))
  rcases c with rfl | ⟨rfl, k, rfl⟩
  · rcases lt_trichotomy a (R d' a' b' x') with k | k | k
    · rw [(cmp_eq_lt_iff _ _).mpr k, sel_lt, hS e]; exact (cmp_low h k).symm
    · rw [(cmp_eq_eq_iff _ _).mpr k, sel_eq]; exact ((cmp_eq_gt_iff _ _).mpr (k.symm.trans_lt R_gt_a)).symm
    · rw [(cmp_eq_gt_iff _ _).mpr k, sel_gt]; exact ((cmp_eq_gt_iff _ _).mpr (k.trans R_gt_a)).symm
  · rw [(cmp_eq_lt_iff _ _).mpr R_pos, sel_lt, hS e]; exact (cmp_low h (nat_lt e k)).symm

/-! ### A bound φ(n,m,B,X) -/

/-- The places (d,a,b) are lexicographically below (d',a',b'). -/
def Lx (d a b d' a' b' : K) : Prop := d < d' ∨ d = d' ∧ (a < a' ∨ a = a' ∧ b < b')
theorem lx_lex (h : Lx d a b d' a' b') : LexLt [d, a, b] [d', a', b'] := by
  rcases h with h | ⟨h, h' | ⟨h', k⟩⟩
  exacts [.inl h, .inr ⟨h, .inl h'⟩, .inr ⟨h, .inr ⟨h', .inl k⟩⟩]
theorem A_lt (h : Lx d a b d' a' b') (ld : d < A d' a' b' x') (la : a < A d' a' b' x') (lb : b < A d' a' b' x') (lx : x < A d' a' b' x') : A d a b x < A d' a' b' x' :=
  lt_of_lex Fn' Fp (cs := [d, a, b]) (ds := [d', a', b']) rfl (lx_lex h) (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl; exacts [ld, la, lb]) lx
theorem one_lt_eps (e : ω ^ z = z) : 1 < z := by simpa using nat_lt e 1
theorem eps_add (e : ω ^ z = z) : IsPrincipal (· + ·) z := by rw [← e]; exact isPrincipal_add_omega0_opow _
/-- **Values with smaller places are below the bound.** -/
theorem R_lt (e : ω ^ A d' a' B X = A d' a' B X) (h : Lx d a b d' a' B ∨ d = d' ∧ a = a' ∧ b = B ∧ jj d a b + x < X) (ld : d < A d' a' B X) (la : a < A d' a' B X) (lb : b < A d' a' B X) (lx : x < A d' a' B X) :
    R d a b x < A d' a' B X := by
  have l1 : 1 + x < A d' a' B X := eps_add e (one_lt_eps e) lx
  by_cases h0 : d = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0; rw [R_zero]; exact l1
  rw [R_ne h0]
  rcases h with h | ⟨rfl, rfl, rfl, h⟩
  · exact A_lt h ld la lb ((add_le_add_left jj_le x).trans_lt l1)
  · exact A_mono _ _ _ h
theorem step_eps : ω ^ svoStep 3 = svoStep 3 := base_fixes Fn' Fp (a := 1) zero_lt_one [0, 0, 0] 0
/-- **Each ordinal γ = ω^γ below φ(n,m,B,X) is a value with places below γ**, and the places (d,a,b) are below (n,m,B), or they are these and the last place is below X. -/
theorem R_ex (hB : B < A n m 0 0) (hX : X < A n m 0 0) {γ : K} (l : γ < A n m B X) (e : ω ^ γ = γ) :
    ∃ d a b x, (Lx d a b n m B ∨ d = n ∧ a = m ∧ b = B ∧ x < X) ∧ a < γ ∧ b < γ ∧ x < γ ∧ R d a b x = γ := by
  have g1 : 1 < γ := one_lt_eps e
  have g0 : 0 < γ := zero_lt_one.trans g1
  have s0 : A n m 0 0 < svoStep 3 := V_lt_svoStep [n, m, 0] 0 3 le_rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨nat_lt step_eps n, nat_lt step_eps m, by simpa using nat_lt step_eps 0⟩) (by simpa using nat_lt step_eps 0)
  have top : A n m B X < svoStep 3 := V_lt_svoStep [n, m, B] X 3 le_rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨nat_lt step_eps n, nat_lt step_eps m, hB.trans s0⟩) (hX.trans s0)
  obtain ⟨t, x, len, v, nf⟩ := FiniteArityVeblenSurj.exists_nf 4 Fn' Fp γ ⟨γ, e⟩ (FiniteArityVeblenSurj.not_fixedAt_of_lt_svoStep g1 (l.trans top))
  obtain ⟨c, d, a, b, rfl⟩ : ∃ c d a b, t = [c, d, a, b] := by
    match t, len with
    | [c, d, a, b], _ => exact ⟨c, d, a, b, rfl⟩
  have c0 : c = 0 := by
    by_contra c0
    have w : svoStep 3 ≤ V F [c, d, a, b] x := by
      rcases FiniteArityVeblen.lex_trichotomy [1, 0, 0, 0] [c, d, a, b] rfl with h | h | h
      · exact (lt_of_lex Fn' Fp (cs := [1, 0, 0, 0]) (ds := [c, d, a, b]) (y := 0) (x := x) rfl h (by rw [v]; simp [g1, g0]) (V_pos Fn' Fp _ _)).le
      · rw [← h]; exact (V_normal Fn' Fp [1, 0, 0, 0]).strictMono.monotone zero_le
      · have no {y : K} (h : y < 0) : False := absurd h (not_lt.mpr zero_le)
        rcases h with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩⟩
        exacts [(c0 (Order.lt_one_iff.mp h)).elim, (no h).elim, (no h).elim, (no h).elim, h.elim]
    rw [v] at w; exact absurd (l.trans top) (not_lt.mpr w)
  subst c0
  have v' : A d a b x = γ := by rw [← v]; exact (congrFun (V_pad Fn' Fp 1 [d, a, b]) x).symm
  have nd : d < γ := by have := nf.1 d (by simp); rwa [v] at this
  have na : a < γ := by have := nf.1 a (by simp); rwa [v] at this
  have nb : b < γ := by have := nf.1 b (by simp); rwa [v] at this
  have nx : x < γ := by have := nf.2; rwa [v] at this
  have fo : Lx d a b n m B ∨ d = n ∧ a = m ∧ b = B ∧ x < X := by
    have no (h : Lx n m B d a b) : False := by
      have h' : Lx n m 0 d a b := h.imp id fun h => ⟨h.1, h.2.imp id fun h => ⟨h.1, zero_le.trans_lt h.2⟩⟩
      have l0 : A n m 0 0 < γ := by
        rw [← v']; exact A_lt h' (by rw [v']; exact nat_lt e n) (by rw [v']; exact nat_lt e m) (by rw [v']; exact g0) (by rw [v']; exact g0)
      have : A n m B X < γ := by
        rw [← v']; exact A_lt h (by rw [v']; exact nat_lt e n) (by rw [v']; exact nat_lt e m) (by rw [v']; exact hB.trans l0) (by rw [v']; exact hX.trans l0)
      exact absurd l (not_lt.mpr this.le)
    rcases lt_trichotomy d n with h | h | h
    · exact .inl (.inl h)
    · rcases lt_trichotomy a m with k | k | k
      · exact .inl (.inr ⟨h, .inl k⟩)
      · rcases lt_trichotomy b B with i | i | i
        · exact .inl (.inr ⟨h, .inr ⟨k, i⟩⟩)
        · refine .inr ⟨h, k, i, ?_⟩
          rw [← v', h, k, i] at l; exact (A_mono _ _ _).lt_iff_lt.mp l
        · exact (no (.inr ⟨h.symm, .inr ⟨k.symm, i⟩⟩)).elim
      · exact (no (.inr ⟨h.symm, .inl k⟩)).elim
    · exact (no (.inl h)).elim
  have n0 : ¬ (d = 0 ∧ a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    have : A 0 0 0 x = ω ^ x := congrFun (V_zeros Fn' Fp 3) x
    rw [this, ← e] at v'
    exact absurd ((isNormal_opow one_lt_omega0).strictMono.injective v') nx.ne
  by_cases j : b = 0 ∧ A d a 0 0 = a
  · obtain ⟨rfl, j'⟩ := j
    have x0 : x ≠ 0 := fun h => by rw [h, j'] at v'; exact na.ne v'
    refine ⟨d, a, 0, x - 1, fo.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, (Ordinal.sub_le_self _ _).trans_lt h.2.2.2⟩, na, nb, (Ordinal.sub_le_self _ _).trans_lt nx, ?_⟩
    rw [R_ne n0, jj, if_pos ⟨rfl, j'⟩, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr x0), v']
  · exact ⟨d, a, b, x, fo, na, nb, nx, by rw [R_ne n0, jj, if_neg j, zero_add, v']⟩
end LogicUnity.CrossRepo.WeakBase.Std.Lad
