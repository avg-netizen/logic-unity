import LogicUnity.Lanes.AstraC4.SourceSingleton
import LogicUnity.Lanes.AstraC4.ObservableRank
import LogicUnity.Lanes.AstraC3.LocalBlocks
import LogicUnity.Lanes.AstraC3.PaddedMoment
import Mathlib.Order.Preorder.Finite

/-! Binary diagonal bounds along support covers from an unequal singleton
into a positive matching singleton. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

/-- A step of the transitive reduction of the singleton digit support.
The digit matrices act from the column `j` into the row `i`. -/
structure LeadingSupportCover (I : MatrixInterp 4) (i j : Fin 4) : Prop where
  distinct : i ≠ j
  reachable : returnsTo I i j
  no_intermediate : ∀ k, k ≠ i → k ≠ j → ¬ (returnsTo I i k ∧ returnsTo I k j)

private theorem support_cover_has_digit (I : MatrixInterp 4) {i j : Fin 4}
    (cover : LeadingSupportCover I i j) :
    ∃ a, IsDigit a ∧ 0 < leading I a i j := by
  have nn (u v : Fin 5) : 0 ≤ digitSum I u v :=
    add_nonneg (add_nonneg (I.nonneg .f u v) (I.nonneg .t u v))
      (add_nonneg (add_nonneg (I.nonneg .d0 u v) (I.nonneg .d1 u v)) (I.nonneg .d2 u v))
  obtain ⟨n, hn⟩ := cover.reachable
  have edge : 0 < digitSum I i.castSucc j.castSucc := by
    induction n with
    | zero =>
      have ne : i.castSucc ≠ j.castSucc := Fin.castSucc_injective _ |>.ne cover.distinct
      simp [Matrix.one_apply_ne ne] at hn
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply] at hn
      obtain ⟨k, hk⟩ : ∃ k : Fin 5, 0 < (digitSum I ^ n) i.castSucc k * digitSum I k j.castSucc := by
        by_contra! none
        exact (not_le_of_gt hn) (Finset.sum_nonpos fun u _ => none u)
      have first := pos_of_mul_pos_left hk (nn k j.castSucc)
      have last := pos_of_mul_pos_right hk first.le
      have hkLast : k ≠ Fin.last 4 := by
        rintro rfl
        have z (a : Sym) : I.mat a (Fin.last 4) j.castSucc = 0 := by
          rw [I.bottom_row, if_neg j.castSucc_ne_last]
        simp only [digitSum, binarySum, ternarySum, Matrix.add_apply, z, add_zero,
          lt_self_iff_false] at last
      obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last hkLast
      by_cases mi : m = i
      · simpa only [mi] using last
      by_cases mj : m = j
      · exact ih (by simpa only [mj] using first)
      exact (cover.no_intermediate m mi mj ⟨⟨n, first⟩, ⟨1, by simpa only [pow_one] using last⟩⟩).elim
  by_contra! none
  have z (a : Sym) (ha : IsDigit a) : I.mat a i.castSucc j.castSucc = 0 :=
    le_antisymm (none a ha) (I.nonneg a _ _)
  simp only [digitSum, binarySum, ternarySum, Matrix.add_apply, z .f trivial, z .t trivial,
    z .d0 trivial, z .d1 trivial, z .d2 trivial, add_zero, lt_self_iff_false] at edge

private theorem eval_pair_entry (I : MatrixInterp 4) (a b : Sym) (i j : Fin 4) :
    I.eval [a, b] i.castSucc j.castSucc = (leading I a * leading I b) i j := by
  have h := congrFun (congrFun (leading_eval I [a, b]) i) j
  simpa only [Matrix.submatrix_apply, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] using h

private theorem eval_pair_diag (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) (i : Fin 4) :
    I.eval [a, b] i.castSucc i.castSucc =
      leading I a i i * leading I b i i := by
  rw [eval_pair_entry, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    by_contra nz
    obtain ⟨left, right⟩ := mul_ne_zero_iff.mp nz
    exact hk (singletons k i ⟨leading_supported I ha i k left,
      leading_supported I hb k i right⟩)
  · simp

private theorem eval_pair_cover {I : MatrixInterp 4} {i j : Fin 4} (hne : i ≠ j)
    (cover : ∀ k, k ≠ i → k ≠ j → ¬ (returnsTo I i k ∧ returnsTo I k j))
    {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) :
    I.eval [a, b] i.castSucc j.castSucc =
      leading I a i i * leading I b i j + leading I a i j * leading I b j j := by
  rw [eval_pair_entry, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {i, j})]
  · simp [hne]
  · intro k _ hk
    have hki : k ≠ i := fun h => hk (by simp [h])
    have hkj : k ≠ j := fun h => hk (by simp [h])
    by_contra nz
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp nz
    exact cover k hki hkj ⟨leading_supported I ha i k h₁, leading_supported I hb k j h₂⟩

private theorem binary_bound {s h v x q a b c w : ℝ} (hh : 0 < h)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (one : h * x + v * b ≤ s * a) (two : h * x + v * a ≤ s * b)
    (gate : h * q ≤ s * b) (fallback : h * x + v * c ≤ s * c + x * w)
    (link : 0 < x + q + a + b + c) : v ≤ s ∧ (0 < x → v < s) := by
  have hx' := mul_nonneg hh.le hx
  have hsum : v * (a + b) + 2 * (h * x) ≤ s * (a + b) := by linarith
  have bound : v ≤ s := by
    by_cases hab : 0 < a + b
    · exact le_of_mul_le_mul_right (by linarith only [hsum, hx']) hab
    · have a0 : a = 0 := by linarith
      have b0 : b = 0 := by linarith
      rw [a0, b0, add_zero, mul_zero, mul_zero] at hsum
      have x0 : x = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [hsum]) hh) hx
      rw [b0, mul_zero] at gate
      have q0 : q = 0 := le_antisymm (nonpos_of_mul_nonpos_right gate hh) hq
      simp only [x0, q0, a0, b0, add_zero, zero_add] at link
      rw [x0, mul_zero, zero_add, zero_mul, add_zero] at fallback
      exact le_of_mul_le_mul_right fallback link
  refine ⟨bound, fun hp => lt_of_le_of_ne bound ?_⟩
  intro eq
  subst v
  linarith only [hsum, mul_pos hh hp]

/-- Across a support cover, a positive matching receiver bounds both binary
scales at an unequal sender. A binary connector makes its own bound strict.
The cover has a trit connector, and it has all three when both sender
binary diagonals are positive. -/
theorem singleton_cover_binary_bounds (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) {i j : Fin 4} (cover : LeadingSupportCover I i j)
    (matching : leading I .t i i = leading I .f i i)
    (different : leading I .t j j ≠ leading I .f j j)
    (binaryPos : 0 < leading I .f i i)
    (tritPos : 0 < leading I .d1 i i) :
    (∃ c : Fin 3, 0 < leading I (tritSym c) i j) ∧
    (0 < leading I .f j j → 0 < leading I .t j j →
      ∀ c : Fin 3, 0 < leading I (tritSym c) i j) ∧
    (∀ a, a = .f ∨ a = .t →
      leading I a j j ≤ leading I .f i i ∧
        (0 < leading I a i j →
          leading I a j j < leading I .f i i)) := by
  let L (a : Sym) := leading I a i i
  let R (a : Sym) := leading I a j j
  let E (a : Sym) := leading I a i j
  have Leq : L .t = L .f := matching
  have nnR (a : Sym) : 0 ≤ R a := I.nonneg a j.castSucc j.castSucc
  have nnE (a : Sym) : 0 ≤ E a := I.nonneg a i.castSucc j.castSucc
  have diag (k : Fin 4) {r : Rule} (dr : DigitRule r) {a b c d : Sym}
      (hl : r.lhs = [a, b]) (hr : r.rhs = [c, d])
      (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d) :
      leading I a k k * leading I b k k =
      leading I c k k * leading I d k k := by
    have h := digit_eq_diagonal I hw dr k.castSucc
    rwa [hl, hr, eval_pair_diag I singletons ha hb, eval_pair_diag I singletons hc hd] at h
  have Lt0 : L .t * L .d0 = L .d1 * L .t :=
    diag i (r := .t0) trivial rfl rfl trivial trivial trivial trivial
  have Lf2 : L .f * L .d2 = L .d1 * L .f :=
    diag i (r := .f2) trivial rfl rfl trivial trivial trivial trivial
  rw [Leq, mul_comm (L .d1)] at Lt0
  rw [mul_comm (L .d1)] at Lf2
  have L0 := mul_left_cancel₀ binaryPos.ne' Lt0
  have L2 := mul_left_cancel₀ binaryPos.ne' Lf2
  have Rt0 : R .t * R .d0 = R .d1 * R .t :=
    diag j (r := .t0) trivial rfl rfl trivial trivial trivial trivial
  have Rf2 : R .f * R .d2 = R .d1 * R .f :=
    diag j (r := .f2) trivial rfl rfl trivial trivial trivial trivial
  have Rf1 : R .f * R .d1 = R .d0 * R .t :=
    diag j (r := .f1) trivial rfl rfl trivial trivial trivial trivial
  have R1 : R .d1 = 0 := by
    by_cases tz : R .t = 0
    · have fn : R .f ≠ 0 := fun fz => different (tz.trans fz.symm)
      rw [tz, mul_zero] at Rf1
      exact (mul_eq_zero.mp Rf1).resolve_left fn
    · have d01 : R .d0 = R .d1 :=
        mul_left_cancel₀ tz (by simpa only [mul_comm (R .t)] using Rt0)
      rw [d01, mul_comm (R .d1), ← sub_eq_zero, ← sub_mul] at Rf1
      exact (mul_eq_zero.mp Rf1).resolve_left (sub_ne_zero.mpr different.symm)
  rw [R1, zero_mul] at Rt0 Rf2
  have entry {r : Rule} {a b c d : Sym} (hl : r.lhs = [a, b]) (hr : r.rhs = [c, d])
      (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d) :
      L c * E d + E c * R d ≤ L a * E b + E a * R b := by
    have h := hw r i.castSucc j.castSucc
    rwa [hl, hr, eval_pair_cover cover.distinct cover.no_intermediate ha hb,
      eval_pair_cover cover.distinct cover.no_intermediate hc hd] at h
  have f0 := entry (r := .f0) rfl rfl trivial trivial trivial trivial
  have f1 := entry (r := .f1) rfl rfl trivial trivial trivial trivial
  have f2 := entry (r := .f2) rfl rfl trivial trivial trivial trivial
  have t0 := entry (r := .t0) rfl rfl trivial trivial trivial trivial
  have t1 := entry (r := .t1) rfl rfl trivial trivial trivial trivial
  have t2 := entry (r := .t2) rfl rfl trivial trivial trivial trivial
  simp only [Leq, L0, L2, R1, mul_zero, add_zero] at f0 f1 f2 t0 t1 t2
  obtain ⟨a, ha, hp⟩ := support_cover_has_digit I cover
  change 0 < E a at hp
  have lf : 0 < E .f + E .t + E .d2 + E .d1 + E .d0 := by
    cases a <;> first | exact False.elim ha | linarith [nnE .f, nnE .t, nnE .d0, nnE .d1, nnE .d2]
  have lt : 0 < E .t + E .f + E .d0 + E .d1 + E .d2 := by linarith only [lf]
  have mul_pos_of_entry {x y : ℝ} {c : Sym} (hx : 0 ≤ x) (hy : 0 < y)
      (h : x + y ≤ L .f * E c) : 0 < E c :=
    pos_of_mul_pos_right ((add_pos_of_nonneg_of_pos hx hy).trans_le h) binaryPos.le
  have trit : ∃ c : Fin 3, 0 < E (tritSym c) := by
    cases a with
    | d0 => exact ⟨0, hp⟩
    | d1 => exact ⟨1, hp⟩
    | d2 => exact ⟨2, hp⟩
    | f =>
      refine ⟨1, ?_⟩
      change 0 < E .d1
      exact mul_pos_of_entry (mul_nonneg (nnE .d2) (nnR .f))
        (mul_pos tritPos hp) (by simpa only [add_comm] using t1)
    | t =>
      refine ⟨1, ?_⟩
      change 0 < E .d1
      exact mul_pos_of_entry (mul_nonneg (nnE .d0) (nnR .t))
        (mul_pos tritPos hp) (by simpa only [add_comm] using f1)
    | lmark | rmark => exact ha.elim
  refine ⟨trit, ?_, ?_⟩
  · intro fp tp c
    have d1 : 0 < E .d1 := by
      obtain ⟨d, hd⟩ := trit
      fin_cases d
      · exact mul_pos_of_entry (mul_nonneg tritPos.le (nnE .t)) (mul_pos hd tp) f1
      · exact hd
      · exact mul_pos_of_entry (mul_nonneg tritPos.le (nnE .f)) (mul_pos hd fp) t1
    have t0' := t0
    have f2' := f2
    rw [(mul_eq_zero.mp Rt0).resolve_left tp.ne', mul_zero, add_zero] at t0'
    rw [(mul_eq_zero.mp Rf2).resolve_left fp.ne', mul_zero, add_zero] at f2'
    fin_cases c
    · exact mul_pos_of_entry (mul_nonneg tritPos.le (nnE .t)) (mul_pos d1 tp) t0'
    · exact d1
    · exact mul_pos_of_entry (mul_nonneg tritPos.le (nnE .f)) (mul_pos d1 fp) f2'
  · rintro _ (rfl | rfl)
    · change R .f ≤ L .f ∧ (0 < E .f → R .f < L .f)
      by_cases hf : R .f = 0
      · simpa only [hf] using (show 0 ≤ L .f ∧ (0 < E .f → 0 < L .f) from
          ⟨binaryPos.le, fun _ => binaryPos⟩)
      have z := (mul_eq_zero.mp Rf2).resolve_left hf
      rw [z, mul_zero, add_zero] at f2
      exact binary_bound tritPos (nnE _) (nnE _) (nnE _) (nnE _) (by simpa only [mul_comm (R .f)] using f2)
        (by simpa only [mul_comm (R .f)] using t1)
        (le_trans (le_add_of_nonneg_right (mul_nonneg (nnE _) (nnR _))) f1)
        (by simpa only [mul_comm (R .f)] using f0) lf
    · change R .t ≤ L .f ∧ (0 < E .t → R .t < L .f)
      by_cases ht0 : R .t = 0
      · simpa only [ht0] using (show 0 ≤ L .f ∧ (0 < E .t → 0 < L .f) from
          ⟨binaryPos.le, fun _ => binaryPos⟩)
      have z := (mul_eq_zero.mp Rt0).resolve_left ht0
      rw [z, mul_zero, add_zero] at t0
      exact binary_bound tritPos (nnE _) (nnE _) (nnE _) (nnE _) (by simpa only [mul_comm (R .t)] using t0)
        (by simpa only [mul_comm (R .t)] using f1)
        (le_trans (le_add_of_nonneg_right (mul_nonneg (nnE _) (nnR _))) t1)
        (by simpa only [mul_comm (R .t)] using t2) lt

/-- A strict interpretation forces an unequal singleton to have a distinct
receiver in the digit support. A maximal proper receiver gives a cover. -/
theorem strict_singleton_unequal_has_cover (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (p : Fin 4) (different : leading I .t p p ≠ leading I .f p p) :
    ∃ i, LeadingSupportCover I i p := by
  have seed : ∃ k, k ≠ p ∧ returnsTo I k p := by
    by_contra! none
    apply different
    apply sourceSingleton_binary_eq I p _ h00 hw hs
    intro a ha i hi
    by_contra hz
    exact none i hi (leading_supported I ha i p hz)
  letI : LE (Fin 4) := ⟨returnsTo I⟩
  letI : IsTrans (Fin 4) (· ≤ ·) := ⟨fun _ _ _ => returns_trans I⟩
  let candidates : Set (Fin 4) := {i | i ≠ p ∧ returnsTo I i p}
  obtain ⟨i, hi⟩ := (Set.toFinite candidates).exists_maximal seed
  have hi' : i ≠ p ∧ returnsTo I i p := hi.1
  have cover (m : Fin 4) (mi : m ≠ i) (mp : m ≠ p) :
      ¬ (returnsTo I i m ∧ returnsTo I m p) := by
    rintro ⟨left, right⟩
    have back : returnsTo I m i := hi.2 (show m ∈ candidates from ⟨mp, right⟩) left
    exact mi (singletons m i ⟨left, back⟩)
  exact ⟨i, hi'.1, hi'.2, cover⟩

/-- When there is just one unequal singleton and each cover receiver has a
positive binary and middle-trit diagonal, one receiver bounds both binary
scales of the unequal singleton. -/
theorem strict_isolated_unequal_binary_bounds (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (p : Fin 4) (different : leading I .t p p ≠ leading I .f p p)
    (isolated : ∀ i, i ≠ p → leading I .t i i = leading I .f i i)
    (positive : ∀ i, LeadingSupportCover I i p → 0 < leading I .f i i ∧ 0 < leading I .d1 i i) :
    ∃ i, LeadingSupportCover I i p ∧
      (∃ c : Fin 3, 0 < leading I (tritSym c) i p) ∧
      (0 < leading I .f p p → 0 < leading I .t p p →
        ∀ c : Fin 3, 0 < leading I (tritSym c) i p) ∧
      (∀ a, a = .f ∨ a = .t → leading I a p p ≤ leading I .f i i ∧
        (0 < leading I a i p → leading I a p p < leading I .f i i)) := by
  obtain ⟨i, cover⟩ := strict_singleton_unequal_has_cover I singletons hw h00 hs p different
  obtain ⟨b, t⟩ := positive i cover
  exact ⟨i, cover, singleton_cover_binary_bounds I singletons hw cover
    (isolated i cover.distinct) different b t⟩

/-- Strictness is impossible if every matching cover receiver has positive
binary and trit diagonals and a binary scale
strictly smaller than the larger binary diagonal at the unequal singleton. -/
theorem no_strict_of_isolated_unequal_binary_dominance (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (p : Fin 4) (different : leading I .t p p ≠ leading I .f p p)
    (isolated : ∀ i, i ≠ p → leading I .t i i = leading I .f i i)
    (positive : ∀ i, LeadingSupportCover I i p → 0 < leading I .f i i ∧ 0 < leading I .d1 i i)
    (smaller : ∀ i, LeadingSupportCover I i p →
      leading I .f i i < max (leading I .f p p) (leading I .t p p)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨i, cover, _, _, bounds⟩ :=
    strict_isolated_unequal_binary_bounds I singletons hw h00 hs p different isolated positive
  have f := (bounds .f (Or.inl rfl)).1
  have t := (bounds .t (Or.inr rfl)).1
  exact (not_lt_of_ge (max_le f t)) (smaller i cover)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singleton_cover_binary_bounds
#print axioms LogicUnity.Lanes.AstraC4.strict_singleton_unequal_has_cover
#print axioms LogicUnity.Lanes.AstraC4.strict_isolated_unequal_binary_bounds
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_isolated_unequal_binary_dominance
