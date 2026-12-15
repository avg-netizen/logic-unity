import LogicUnity.CrossRepo.RnUnmarkedCore313
import LogicUnity.CrossRepo.RnCanonicalValueLimit
import LogicUnity.CrossRepo.RnAnFamilyLaws
import LogicUnity.CrossRepo.RnHardWall

/-!
# Exact Order-Type Laws for `canonicalAnswer 2` and `valueIndex`

Bridges Astra's `RnII3Canonical313` / `RnCanonicalValueLimit` (`canonicalAnswer 2`,
`valueIndex`) with `RnUnmarkedCore313` (`unmarkedOrderType`, `coreBound`) and
`RnAnFamilyLaws` (`ge_mul_omega`), proving in Lean 4 (zero `sorry`, standard axioms):

1. `canonicalAnswer_two_eq_unmarkedOrderType`:
   `canonicalAnswer 2 = unmarkedOrderType`.
   Hence `canonicalAnswer 2 ≤ coreBound` and `canonicalAnswer 2` is additively indecomposable.
2. `add_mem_unmarkedMaxima_iff`:
   For every `H₁ ∈ unmarkedMaxima` and `x : Ord`,
   `H₁ + x ∈ unmarkedMaxima ↔ x ∈ unmarkedMaxima`.
3. `valueIndex_add` and `valueIndex_mul_nat`:
   Exact shift-additivity of `RnCanonicalValueLimit.valueIndex`:
   `valueIndex (addRange a b) = valueIndex a + valueIndex b`,
   `valueIndex (mulNatRange a n) = valueIndex a * n`.
4. `wrapMulOmega` and `mul_omega_lt_coreBound`:
   An explicit finite-code constructor `wrapMulOmega c` satisfying `pattern 2 (wrapMulOmega c)`
   and `canonicalValue 2 c * ω < canonicalValue 2 (wrapMulOmega c) < coreBound`.
   Hence `∀ H ∈ unmarkedMaxima, H * ω < coreBound`.
5. `canonicalAnswer_two_mul_omega_lt`:
   `∀ γ < canonicalAnswer 2, γ * ω < canonicalAnswer 2`.
   (Note: this corrects the paper shorthand in `2026-12-15-rn-unmarked-maxima-order-type-vs-carlson-core.md`
   §3.2, which conflated `γ ↦ γ * ω` closure with full multiplicative indecomposability.)
-/

namespace LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws

open OriginalProblems.Patterns Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnII3Canonical313
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnUnmarkedCore313
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnAnFamily
open LogicUnity.CrossRepo.RnHardWall
open LogicUnity.CrossRepo.RnCodedMinima
open Proofs.N61
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. Bridge `canonicalAnswer 2 = unmarkedOrderType` -/

theorem unmarkedMaxima_eq_canonicalRange :
    unmarkedMaxima = canonicalRange 2 :=
  image_eq_canonicalRange

theorem canonicalAnswer_two_eq_unmarkedOrderType :
    canonicalAnswer 2 = unmarkedOrderType :=
  ((ii3_two_iff unmarkedOrderType).mp
    ((ii3_two_iff_complete_image unmarkedOrderType).mpr ⟨unmarkedMaxima_orderIso⟩)).symm

theorem canonicalAnswer_two_le_coreBound :
    canonicalAnswer 2 ≤ coreBound := by
  rw [canonicalAnswer_two_eq_unmarkedOrderType]
  exact unmarkedOrderType_le_coreBound

theorem canonicalAnswer_two_add_indecomp {γ : O} (hγ : γ < canonicalAnswer 2) :
    γ + canonicalAnswer 2 = canonicalAnswer 2 := by
  rw [canonicalAnswer_two_eq_unmarkedOrderType] at hγ ⊢
  exact unmarkedOrderType_add_indecomp hγ

/-! ## 2. Exact hard-wall shift invariance of `unmarkedMaxima` / `canonicalRange 2` -/

theorem hardWall_of_hardWall_add {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {H₁ x : O} (hH₁ : HardWall rows H₁) (hadd : HardWall rows (H₁ + x)) :
    HardWall rows x := by
  intro u hu y hy h1uy
  have hle : u ≤ y := (hR.2 1 Nat.one_pos (by decide) u y).mp h1uy |>.1
  have h1 : rows 1 (H₁ + u) (H₁ + y) := (shift_row hR hH₁ (Or.inl rfl) hle).mpr h1uy
  exact hadd (H₁ + u) ((add_le_add_iff_left H₁).mpr hu) (H₁ + y)
    ((add_lt_add_iff_left H₁).mpr hy) h1

theorem add_mem_unmarkedMaxima_iff {H₁ x : O} (h₁ : H₁ ∈ unmarkedMaxima) :
    H₁ + x ∈ unmarkedMaxima ↔ x ∈ unmarkedMaxima := by
  constructor
  · intro hadd
    have h₁' := mem_unmarkedMaxima_iff_wilkenHardWall.mp h₁
    have hadd' := mem_unmarkedMaxima_iff_wilkenHardWall.mp hadd
    apply mem_unmarkedMaxima_iff_wilkenHardWall.mpr
    refine ⟨le_add_self.trans_lt hadd'.1,
      hardWall_of_hardWall_add RnWilken313.presents_rows h₁'.2 hadd'.2⟩
  · exact add_mem_unmarkedMaxima h₁

theorem add_mem_canonicalRange_iff {H₁ x : O} (h₁ : H₁ ∈ canonicalRange 2) :
    H₁ + x ∈ canonicalRange 2 ↔ x ∈ canonicalRange 2 := by
  rw [← unmarkedMaxima_eq_canonicalRange] at h₁ ⊢
  exact add_mem_unmarkedMaxima_iff h₁

theorem zero_mem_canonicalRange : (0 : O) ∈ canonicalRange 2 := by
  rw [← unmarkedMaxima_eq_canonicalRange, mem_unmarkedMaxima_iff_wilkenHardWall]
  refine ⟨?_, hardWall_zero RnWilken313.presents_rows⟩
  by_contra h
  have h0 : coreBound = 0 := le_antisymm (not_lt.mp h) zero_le
  have hv : RnLimitRowCode.value 0 ∈ unmarkedMaxima := by
    rw [unmarkedMaxima_eq_canonicalRange]
    exact ⟨RnLimitIterationCode.encode 0, RnLimitIterationCode.encode_pattern 0, rfl⟩
  have hlt := (mem_unmarkedMaxima_iff_wilkenHardWall.mp hv).1
  rw [h0] at hlt
  exact not_lt.mpr zero_le hlt

noncomputable def addRange (a b : canonicalRange 2) : canonicalRange 2 :=
  ⟨a.val + b.val, (add_mem_canonicalRange_iff a.property).mpr b.property⟩

noncomputable def mulNatRange (a : canonicalRange 2) : ℕ → canonicalRange 2
  | 0 => ⟨0, zero_mem_canonicalRange⟩
  | n + 1 => addRange (mulNatRange a n) a

theorem mulNatRange_val (a : canonicalRange 2) :
    ∀ n : ℕ, (mulNatRange a n).val = a.val * (n : O)
  | 0 => by simp [mulNatRange]
  | n + 1 => by
    simp only [mulNatRange, addRange, mulNatRange_val a n, Nat.cast_succ, mul_add_one]

/-! ## 3. Exact shift-additivity of `valueIndex` -/

private abbrev smallSeg (a : canonicalRange 2) :=
  {x : (canonicalAnswer 2).ToType //
    ((canonicalAnswer_iso 2).symm ⟨(Ordinal.ToType.mk.symm x).1, (Ordinal.ToType.mk.symm x).2⟩).val < a.val}

private noncomputable def segIsoToType (a : canonicalRange 2) :
    smallSeg a ≃o (valueIndex a).ToType :=
  { toFun := fun x =>
      Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.1).1, by
        have hx := x.2
        have hlt := (valueIndex_lt_iff
          ((canonicalAnswer_iso 2).symm ⟨(Ordinal.ToType.mk.symm x.1).1, (Ordinal.ToType.mk.symm x.1).2⟩)
          a).mpr hx
        simpa [valueIndex] using hlt⟩
    invFun := fun y =>
      ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1,
        Set.mem_Iio.mpr ((Set.mem_Iio.mp (Ordinal.ToType.mk.symm y).2).trans (valueIndex_lt_answer a))⟩, by
        have hy : (Ordinal.ToType.mk.symm y).1 < valueIndex a := Set.mem_Iio.mp (Ordinal.ToType.mk.symm y).2
        have hlt := (valueIndex_lt_iff
          ((canonicalAnswer_iso 2).symm ⟨(Ordinal.ToType.mk.symm y).1,
            hy.trans (valueIndex_lt_answer a)⟩) a).mp (by
            simpa [valueIndex] using hy)
        simpa [OrderIso.symm_apply_apply] using hlt⟩
    left_inv := fun x => Subtype.ext (by
      apply (Ordinal.ToType.mk.symm : (canonicalAnswer 2).ToType ≃o Set.Iio (canonicalAnswer 2)).injective
      apply Subtype.ext
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.1).1, _⟩)).1, _⟩)).1 =
        (Ordinal.ToType.mk.symm x.1).1
      simp only [OrderIso.symm_apply_apply])
    right_inv := fun y => by
      apply (Ordinal.ToType.mk.symm : (valueIndex a).ToType ≃o Set.Iio (valueIndex a)).injective
      apply Subtype.ext
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1, _⟩)).1, _⟩)).1 =
        (Ordinal.ToType.mk.symm y).1
      simp only [OrderIso.symm_apply_apply]
    map_rel_iff' := fun {x y} => by
      change Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.1).1, _⟩ ≤
        Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y.1).1, _⟩ ↔ x.1 ≤ y.1
      rw [(Ordinal.ToType.mk : Set.Iio (valueIndex a) ≃o (valueIndex a).ToType).le_iff_le]
      change (Ordinal.ToType.mk.symm x.1).1 ≤ (Ordinal.ToType.mk.symm y.1).1 ↔ x.1 ≤ y.1
      exact (Ordinal.ToType.mk.symm : (canonicalAnswer 2).ToType ≃o Set.Iio (canonicalAnswer 2)).le_iff_le }

private theorem valueIndex_eq_type_smallSeg (a : canonicalRange 2) :
    valueIndex a = Ordinal.type ((· < ·) : smallSeg a → smallSeg a → Prop) := by
  have h := Ordinal.type_eq.mpr ⟨(segIsoToType a).toRelIsoLT⟩
  rw [Ordinal.type_toType] at h
  exact h.symm

/-- **Exact shift-additivity of `valueIndex`**:
`valueIndex (a + b) = valueIndex a + valueIndex b` for all `a, b ∈ canonicalRange 2`. -/
theorem valueIndex_add (a b : canonicalRange 2) :
    valueIndex (addRange a b) = valueIndex a + valueIndex b := by
  rw [valueIndex_eq_type_smallSeg (addRange a b),
      valueIndex_eq_type_smallSeg a,
      valueIndex_eq_type_smallSeg b,
      ← Ordinal.type_sum_lex]
  let toRange (x : (canonicalAnswer 2).ToType) : canonicalRange 2 :=
    (canonicalAnswer_iso 2).symm ⟨(Ordinal.ToType.mk.symm x).1, (Ordinal.ToType.mk.symm x).2⟩
  let ofRange (w : canonicalRange 2) : (canonicalAnswer 2).ToType :=
    Ordinal.ToType.mk ⟨valueIndex w, valueIndex_lt_answer w⟩
  have toRange_ofRange (w : canonicalRange 2) : toRange (ofRange w) = w := by
    simp only [toRange, ofRange, OrderIso.symm_apply_apply]
    exact (canonicalAnswer_iso 2).symm_apply_apply w
  have ofRange_toRange (x : (canonicalAnswer 2).ToType) : ofRange (toRange x) = x := by
    simp only [toRange, ofRange, valueIndex]
    have h1 : (canonicalAnswer_iso 2 ((canonicalAnswer_iso 2).symm
        ⟨(Ordinal.ToType.mk.symm x).1, (Ordinal.ToType.mk.symm x).2⟩)).val =
        (Ordinal.ToType.mk.symm x).1 :=
      congrArg Subtype.val ((canonicalAnswer_iso 2).apply_symm_apply _)
    have h2 : (⟨(canonicalAnswer_iso 2 ((canonicalAnswer_iso 2).symm
        ⟨(Ordinal.ToType.mk.symm x).1, (Ordinal.ToType.mk.symm x).2⟩)).val,
        valueIndex_lt_answer _⟩ : Set.Iio (canonicalAnswer 2)) = Ordinal.ToType.mk.symm x :=
      Subtype.ext h1
    rw [h2, OrderIso.apply_symm_apply]
  have toRange_lt_iff (x y : (canonicalAnswer 2).ToType) :
      (toRange x).val < (toRange y).val ↔ x < y := by
    rw [← valueIndex_lt_iff]
    change (canonicalAnswer_iso 2 ((canonicalAnswer_iso 2).symm _)).val <
      (canonicalAnswer_iso 2 ((canonicalAnswer_iso 2).symm _)).val ↔ x < y
    simp only [OrderIso.apply_symm_apply]
    exact (Ordinal.ToType.mk.symm : (canonicalAnswer 2).ToType ≃o Set.Iio (canonicalAnswer 2)).lt_iff_lt
  let f : smallSeg a ⊕ smallSeg b → smallSeg (addRange a b)
    | Sum.inl x => ⟨x.1, lt_of_lt_of_le x.2 le_self_add⟩
    | Sum.inr y =>
      ⟨ofRange (addRange a (toRange y.1)), by
        change (toRange (ofRange (addRange a (toRange y.1)))).val < (addRange a b).val
        rw [toRange_ofRange]
        exact (add_lt_add_iff_left a.val).mpr y.2⟩
  let g : smallSeg (addRange a b) → smallSeg a ⊕ smallSeg b := fun z =>
    if h : (toRange z.1).val < a.val then
      Sum.inl ⟨z.1, h⟩
    else
      let d : O := (toRange z.1).val - a.val
      have ha_le : a.val ≤ (toRange z.1).val := not_lt.mp h
      have hadd : a.val + d = (toRange z.1).val := Ordinal.add_sub_cancel_of_le ha_le
      have hd_mem : d ∈ canonicalRange 2 :=
        (add_mem_canonicalRange_iff a.property).mp (hadd.symm ▸ (toRange z.1).property)
      have hd_lt : d < b.val := by
        rw [← add_lt_add_iff_left a.val, hadd]
        exact z.2
      Sum.inr ⟨ofRange ⟨d, hd_mem⟩, by
        change (toRange (ofRange ⟨d, hd_mem⟩)).val < b.val
        rwa [toRange_ofRange]⟩
  have hfg : Function.LeftInverse g f := by
    rintro (x | y)
    · simp only [f, g]
      rw [dif_pos x.2]
    · have hnot : ¬ (toRange (ofRange (addRange a (toRange y.1)))).val < a.val := by
        rw [toRange_ofRange]
        exact not_lt.mpr le_self_add
      simp only [f, g, dif_neg hnot]
      congr 1
      apply Subtype.ext
      have hsub : (toRange (ofRange (addRange a (toRange y.1)))).val - a.val = (toRange y.1).val := by
        rw [toRange_ofRange]
        exact Ordinal.add_sub_cancel a.val (toRange y.1).val
      trans ofRange (toRange y.1)
      · dsimp only
        congr 1
        exact Subtype.ext hsub
      · exact ofRange_toRange y.1
  have hgf : Function.RightInverse g f := by
    intro z
    by_cases h : (toRange z.1).val < a.val
    · simp only [g, dif_pos h, f]
    · simp only [g, dif_neg h, f]
      apply Subtype.ext
      have ha_le : a.val ≤ (toRange z.1).val := not_lt.mp h
      trans ofRange (toRange z.1)
      · dsimp only
        congr 1
        apply Subtype.ext
        change a.val + (toRange (ofRange _)).val = (toRange z.1).val
        rw [toRange_ofRange]
        exact Ordinal.add_sub_cancel_of_le ha_le
      · exact ofRange_toRange z.1
  have hrel : ∀ u v : smallSeg a ⊕ smallSeg b,
      Sum.Lex (· < ·) (· < ·) u v ↔ f u < f v := by
    intro u v
    cases u with
    | inl x =>
      cases v with
      | inl x' =>
        simp only [Sum.lex_inl_inl, f]
        exact Iff.rfl
      | inr y =>
        refine iff_of_true (Sum.Lex.sep x y) ?_
        change x.1 < ofRange (addRange a (toRange y.1))
        rw [← toRange_lt_iff, toRange_ofRange]
        exact x.2.trans_le le_self_add
    | inr y =>
      cases v with
      | inl x =>
        simp only [Sum.lex_inr_inl, false_iff, f, Subtype.mk_lt_mk]
        rw [← toRange_lt_iff, toRange_ofRange]
        exact not_lt.mpr (x.2.le.trans le_self_add)
      | inr y' =>
        simp only [Sum.lex_inr_inr, f]
        change y.1 < y'.1 ↔ ofRange (addRange a (toRange y.1)) < ofRange (addRange a (toRange y'.1))
        rw [← toRange_lt_iff (ofRange _) (ofRange _), toRange_ofRange, toRange_ofRange]
        change y.1 < y'.1 ↔ a.val + (toRange y.1).val < a.val + (toRange y'.1).val
        rw [add_lt_add_iff_left, toRange_lt_iff]
  exact (Ordinal.type_eq.mpr ⟨⟨⟨f, g, hfg, hgf⟩, fun {u v} => (hrel u v).symm⟩⟩).symm

theorem valueIndex_zero : valueIndex ⟨0, zero_mem_canonicalRange⟩ = 0 := by
  apply le_antisymm _ zero_le
  by_contra h
  have hpos : 0 < valueIndex ⟨0, zero_mem_canonicalRange⟩ := pos_iff_ne_zero.mpr (fun h0 => h h0.le)
  obtain ⟨a, ha⟩ := valueIndex_surjective_below (hpos.trans (valueIndex_lt_answer _))
  have hlt : a.val < (0 : O) := (valueIndex_lt_iff a ⟨0, zero_mem_canonicalRange⟩).mp (ha.symm ▸ hpos)
  exact not_lt.mpr zero_le hlt

theorem valueIndex_mul_nat (a : canonicalRange 2) :
    ∀ n : ℕ, valueIndex (mulNatRange a n) = valueIndex a * (n : O)
  | 0 => by simp [mulNatRange, valueIndex_zero]
  | n + 1 => by
    rw [mulNatRange, valueIndex_add, valueIndex_mul_nat a n, Nat.cast_succ, mul_add_one]

/-! ## 4. Explicit `wrapMulOmega` code constructor and `H * ω < coreBound` -/

/-- Wrap any valid order-two code `c` with a fresh root `0` reaching every point in row 1
and a fresh top point `size c + 1`. -/
noncomputable def wrapRel (c r i j : ℕ) : Bool := by
  classical
  exact if r = 1 then
    decide (i = j ∨ (i = 0 ∧ j < size c + 2) ∨
      (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 1 (i - 1) (j - 1)))
  else
    decide (i = j ∨
      (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 2 (i - 1) (j - 1)))

@[irreducible] noncomputable def wrapMulOmega (c : ℕ) : ℕ :=
  encodeMatrix 2 (size c + 2) (wrapRel c)

theorem wrapMulOmega_size (c : ℕ) : size (wrapMulOmega c) = size c + 2 := by
  unfold wrapMulOmega; exact size_encodeMatrix _ _ _

theorem wrapMulOmega_first {c i j : ℕ} (hi : i < size c + 2) (hj : j < size c + 2) :
    rel (wrapMulOmega c) 1 i j ↔
      i = j ∨ (i = 0 ∧ j < size c + 2) ∨
        (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 1 (i - 1) (j - 1)) := by
  unfold wrapMulOmega
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [wrapRel]

theorem wrapMulOmega_second {c i j : ℕ} (hi : i < size c + 2) (hj : j < size c + 2) :
    rel (wrapMulOmega c) 2 i j ↔
      i = j ∨ (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 2 (i - 1) (j - 1)) := by
  unfold wrapMulOmega
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [wrapRel]

private theorem pattern_rel_le {c r x y : ℕ} (hc : pattern 2 c) (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (hx : x < size c) (hy : y < size c) (hxy : rel c r x y) : x ≤ y := by
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · have h := (hc.2 0 (by decide) x hx y hy y hy).2.1 hxy
    simpa [rel] using h
  · have h1 := (hc.2 1 (by decide) x hx y hy y hy).2.1 hxy
    have h0 := (hc.2 0 (by decide) x hx y hy y hy).2.1 h1
    simpa [rel] using h0

theorem wrapMulOmega_pattern {c : ℕ} (hc : pattern 2 c) : pattern 2 (wrapMulOmega c) := by
  refine ⟨by rw [wrapMulOmega_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [wrapMulOmega_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (wrapMulOmega c) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, wrapMulOmega_first hx hx, wrapMulOmega_first hx hy,
      wrapMulOmega_first hy hz, wrapMulOmega_first hx hz, hz0]
    refine ⟨Or.inl trivial, ?_, ?_, ?_⟩
    · rintro (rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩)
      · exact le_rfl
      · omega
      · have := pattern_rel_le hc le_rfl (by decide) (by omega) (by omega) hxy
        omega
    · intro hxy hyz
      rcases hxy with rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩
      · exact hyz
      · exact Or.inr (Or.inl ⟨rfl, hz⟩)
      · rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, _, hz0', hzs, hyz⟩
        · exact Or.inr (Or.inr ⟨hx0, hxs, hy0, hys, hxy⟩)
        · omega
        · exact Or.inr (Or.inr ⟨hx0, hxs, hz0', hzs,
            (hc.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1
              hxy hyz⟩)
    · intro hxy hyz hxz
      rcases hxz with rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hz0', hzs, hxz⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨rfl, hy⟩)
      · exact Or.inr (Or.inr ⟨hx0, hxs, by omega, by omega,
          (hc.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
            (by simpa [rel] using (show x - 1 ≤ y - 1 by omega))
            (by simpa [rel] using (show y - 1 ≤ z - 1 by omega))
            hxz⟩)
  · simp only [show 1 + 1 = 2 from rfl, wrapMulOmega_second hx hx, wrapMulOmega_second hx hy,
      wrapMulOmega_second hy hz, wrapMulOmega_second hx hz,
      wrapMulOmega_first hx hy, wrapMulOmega_first hy hz]
    refine ⟨Or.inl trivial, ?_, ?_, ?_⟩
    · rintro (rfl | ⟨hx0, hxs, hy0, hys, hxy⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hx0, hxs, hy0, hys,
          (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).2.1 hxy⟩)
    · intro hxy hyz
      rcases hxy with rfl | ⟨hx0, hxs, hy0, hys, hxy⟩
      · exact hyz
      · rcases hyz with rfl | ⟨_, _, hz0', hzs, hyz⟩
        · exact Or.inr ⟨hx0, hxs, hy0, hys, hxy⟩
        · exact Or.inr ⟨hx0, hxs, hz0', hzs,
            (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1
              hxy hyz⟩
    · intro hxy hyz hxz
      rcases hxz with rfl | ⟨hx0, hxs, hz0', hzs, hxz⟩
      · rcases hxy with rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩
        · exact Or.inl rfl
        · rcases hyz with rfl | ⟨hy0, _⟩ | ⟨hy0, _, _, _, _⟩
          · exact Or.inl rfl
          · exact Or.inl (by omega)
          · omega
        · rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, _, hz0', hzs, hyz⟩
          · exact Or.inl rfl
          · omega
          · have h1 := pattern_rel_le hc le_rfl (by decide) (by omega) (by omega) hxy
            have h2 := pattern_rel_le hc le_rfl (by decide) (by omega) (by omega) hyz
            exact Or.inl (by omega)
      · have hxy' : rel c 1 (x - 1) (y - 1) := by
          rcases hxy with rfl | ⟨hx0', _⟩ | ⟨_, _, _, _, h⟩
          · exact (hc.2 0 (by decide) (x - 1) (by omega) (x - 1) (by omega) (x - 1) (by omega)).1
          · omega
          · exact h
        have hyz' : rel c 1 (y - 1) (z - 1) := by
          rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, _, _, _, h⟩
          · exact (hc.2 0 (by decide) (y - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).1
          · omega
          · exact h
        have hyle : x - 1 ≤ y - 1 := pattern_rel_le hc le_rfl (by decide) (by omega) (by omega) hxy'
        have hyz_le : y - 1 ≤ z - 1 := pattern_rel_le hc le_rfl (by decide) (by omega) (by omega) hyz'
        have hy_pos : 0 < y := by
          rcases hxy with rfl | ⟨hx0', _⟩ | ⟨_, _, hy0, _, _⟩ <;> omega
        have hy_le : y ≤ size c := by
          rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, hys, _, _, _⟩ <;> omega
        exact Or.inr ⟨hx0, hxs, hy_pos, hy_le,
          (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
            hxy' hyz' hxz⟩

/-- **Strict `· ω` jump via `wrapMulOmega`**:
`canonicalValue 2 c * ω < canonicalValue 2 (wrapMulOmega c)` in every pure two-row presentation. -/
theorem mul_omega_lt_wrapMulOmega {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) :
    canonicalValue 2 c * ω < canonicalValue 2 (wrapMulOmega c) := by
  let H : O := canonicalValue 2 c
  have hVc : valueIs rows 2 c H := by
    dsimp only [H]
    rw [← codeValue_eq_canonical hR hc]
    exact codeValue_valueIs hR hc
  have hH : HardWall rows H :=
    hardWall_of_valueIs hR (by decide) (fun _ _ hk => hk) hc hVc
  have hVw : valueIs rows 2 (wrapMulOmega c) (canonicalValue 2 (wrapMulOmega c)) := by
    rw [← codeValue_eq_canonical hR (wrapMulOmega_pattern hc)]
    exact codeValue_valueIs hR (wrapMulOmega_pattern hc)
  obtain ⟨μ, hμ, hμmax⟩ := hVw.1
  let m : ℕ := size c + 1
  have hm_size : size (wrapMulOmega c) = m + 1 := by
    rw [wrapMulOmega_size]
  let Q : (ℕ → O) → Prop := fun g =>
    (∀ i j, i < j → j ≤ m → g i < g j) ∧
    (∀ r, r ≤ 2 → ∀ i j, i ≤ m → j ≤ m →
      rel (wrapMulOmega c) r i j → rows r (g i) (g j))
  have hQ_shift : ∀ K g, HardWall rows K → (∀ i ≤ m, K ≤ g i) → Q g → Q (fun i => g i - K) := by
    intro K g hK hKg hQg
    refine ⟨fun i j hij hjm => sub_lt_sub_of_le (hKg i (hij.le.trans hjm)) (hQg.1 i j hij hjm), ?_⟩
    intro r hr i j him hjm hrel
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have hij : i ≤ j := by simpa [rel] using hrel
      have hle : g i ≤ g j := by
        rcases hij.lt_or_eq with hlt | rfl
        · exact (hQg.1 i j hlt hjm).le
        · exact le_rfl
      have hsub : g i - K ≤ g j - K := by
        rcases hle.lt_or_eq with hlt | heq
        · exact (sub_lt_sub_of_le (hKg i him) hlt).le
        · rw [heq]
      exact (hR.1 _ _).2 hsub
    · have hr1 := hQg.2 1 (by decide) i j him hjm hrel
      have hle := ((hR.2 1 Nat.one_pos (by decide) (g i) (g j)).mp hr1).1
      exact (shift_down hR hK (Or.inl rfl) (hKg i him) hle).mpr hr1
    · have hr2 := hQg.2 2 le_rfl i j him hjm hrel
      have hle := ((hR.2 2 (by decide) le_rfl (g i) (g j)).mp hr2).1
      exact (shift_down hR hK (Or.inr rfl) (hKg i him) hle).mpr hr2
  have hQ_fit : ∀ g, Q g → g m ≤ H → False := by
    intro g hQg hgm
    let ν : Fin (size c) → O := fun i => g (i.val + 1)
    have hν_mono : StrictMono ν := fun i j hij =>
      hQg.1 (i.val + 1) (j.val + 1) (Nat.succ_lt_succ hij) (by have := j.isLt; omega)
    have hν_cov : covers rows 2 c ν := by
      refine ⟨hν_mono, ?_⟩
      intro r hr i j hrel
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · exact (hR.1 _ _).2 (hν_mono.monotone (by simpa [rel] using hrel))
      · apply hQg.2 1 (by decide) (i.val + 1) (j.val + 1)
          (by have := i.isLt; omega) (by have := j.isLt; omega)
        rw [wrapMulOmega_first (by have := i.isLt; omega) (by have := j.isLt; omega)]
        exact Or.inr (Or.inr ⟨by omega, by have := i.isLt; omega, by omega, by have := j.isLt; omega,
          by simpa using hrel⟩)
      · apply hQg.2 2 le_rfl (i.val + 1) (j.val + 1)
          (by have := i.isLt; omega) (by have := j.isLt; omega)
        rw [wrapMulOmega_second (by have := i.isLt; omega) (by have := j.isLt; omega)]
        exact Or.inr ⟨by omega, by have := i.isLt; omega, by omega, by have := j.isLt; omega,
          by simpa using hrel⟩
    have hlt : H < g m := value_lt_of_cover_lt hc hVc hν_cov (fun i =>
      hQg.1 (i.val + 1) m (by have := i.isLt; omega) le_rfl)
    exact (not_le.mpr hlt) hgm
  let g0 : ℕ → O := fun i => if h : i < size (wrapMulOmega c) then μ ⟨i, h⟩ else 0
  have hQg0 : Q g0 := by
    refine ⟨fun i j hij hjm => ?_, fun r hr i j him hjm hrel => ?_⟩
    · have hi : i < size (wrapMulOmega c) := by omega
      have hj : j < size (wrapMulOmega c) := by omega
      simp only [g0, dif_pos hi, dif_pos hj]
      exact hμ.1 hij
    · have hi : i < size (wrapMulOmega c) := by omega
      have hj : j < size (wrapMulOmega c) := by omega
      simp only [g0, dif_pos hi, dif_pos hj]
      exact hμ.2 r hr ⟨i, hi⟩ ⟨j, hj⟩ hrel
  have hle0 : ∀ i ≤ m, g0 0 ≤ g0 i := by
    intro i him
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact le_rfl
    · exact (hQg0.1 0 i hpos him).le
  have hroot0 : rows 1 (g0 0) (g0 m) := by
    apply hQg0.2 1 (by decide) 0 m (Nat.zero_le m) le_rfl
    rw [wrapMulOmega_first (by omega) (by omega)]
    exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  have hge : H * ω ≤ g0 0 := ge_mul_omega hR hH hQ_shift hQ_fit hQg0 hle0 hroot0
  have htop_eq : g0 m = canonicalValue 2 (wrapMulOmega c) := by
    have hm_lt : m < size (wrapMulOmega c) := by omega
    simp only [g0, dif_pos hm_lt]
    have hlast := greatest_eq_last (wrapMulOmega_pattern hc).1 hμ.1 hμmax
    convert hlast using 2
    apply Fin.ext
    change m = size (wrapMulOmega c) - 1
    omega
  exact hge.trans_lt ((hQg0.1 0 m (by omega) le_rfl).trans_eq htop_eq)

/-- Every hard wall in `unmarkedMaxima` satisfies `H * ω < coreBound`. -/
theorem mul_omega_lt_coreBound {H : O} (hH : H ∈ unmarkedMaxima) :
    H * ω < coreBound := by
  rw [unmarkedMaxima_eq_canonicalRange] at hH
  obtain ⟨c, hc, rfl⟩ := hH
  have hlt := mul_omega_lt_wrapMulOmega RnWilken313.presents_rows hc
  have hmem : canonicalValue 2 (wrapMulOmega c) ∈ unmarkedMaxima := by
    rw [unmarkedMaxima_eq_canonicalRange]
    exact ⟨wrapMulOmega c, wrapMulOmega_pattern hc, rfl⟩
  exact hlt.trans (mem_unmarkedMaxima_iff_wilkenHardWall.mp hmem).1

/-! ## 5. Closure of `canonicalAnswer 2` under `γ ↦ γ * ω` -/

/-- **`canonicalAnswer 2` (= `unmarkedOrderType`) is closed under `γ ↦ γ * ω`**. -/
theorem canonicalAnswer_two_mul_omega_lt {γ : O} (hγ : γ < canonicalAnswer 2) :
    γ * ω < canonicalAnswer 2 := by
  obtain ⟨a, ha⟩ := valueIndex_surjective_below hγ
  have ha_mem : a.val ∈ unmarkedMaxima := by
    rw [unmarkedMaxima_eq_canonicalRange]; exact a.property
  have hlt_core : a.val * ω < coreBound := mul_omega_lt_coreBound ha_mem
  obtain ⟨B, hB_mem, hle_B⟩ := unmarkedMaxima_cofinal_coreBound hlt_core
  let b : canonicalRange 2 := ⟨B, unmarkedMaxima_eq_canonicalRange ▸ hB_mem⟩
  have hle : γ * ω ≤ valueIndex b := by
    by_cases hγ0 : γ = 0
    · simp [hγ0]
    · have hγpos : 0 < γ := pos_iff_ne_zero.mpr hγ0
      have hnat : ∀ n : ℕ, γ * (n : O) ≤ valueIndex b := by
        intro n
        rw [← ha, ← valueIndex_mul_nat a n]
        refine ((valueIndex_le_iff (mulNatRange a n) b).mpr ?_)
        rw [mulNatRange_val]
        exact ((mul_le_mul_right (natCast_lt_omega0 n).le a.val).trans hle_B)
      by_contra hlt
      have hlt' : valueIndex b < γ * ω := not_le.mp hlt
      have hq_lt : valueIndex b / γ < ω := by
        by_contra hq
        have h1 : γ * ω ≤ γ * (valueIndex b / γ) := mul_le_mul_right (not_lt.mp hq) γ
        have h2 : γ * (valueIndex b / γ) ≤ valueIndex b :=
          calc
            γ * (valueIndex b / γ) ≤ γ * (valueIndex b / γ) + valueIndex b % γ := le_self_add
            _ = valueIndex b := Ordinal.div_add_mod (valueIndex b) γ
        exact not_lt.mpr (h1.trans h2) hlt'
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq_lt
      have hmod : valueIndex b % γ < γ := Ordinal.mod_lt (valueIndex b) hγ0
      have hbound : valueIndex b < γ * ((n + 1 : ℕ) : O) := by
        calc
          valueIndex b = γ * (valueIndex b / γ) + valueIndex b % γ :=
            (Ordinal.div_add_mod (valueIndex b) γ).symm
          _ < γ * (valueIndex b / γ) + γ := (add_lt_add_iff_left _).mpr hmod
          _ = γ * (n : O) + γ := by rw [hn]
          _ = γ * ((n + 1 : ℕ) : O) := by rw [Nat.cast_succ, mul_add_one]
      exact not_lt.mpr (hnat (n + 1)) hbound
  exact hle.trans_lt (valueIndex_lt_answer b)

theorem unmarkedOrderType_mul_omega_lt {γ : O} (hγ : γ < unmarkedOrderType) :
    γ * ω < unmarkedOrderType := by
  rw [← canonicalAnswer_two_eq_unmarkedOrderType] at hγ ⊢
  exact canonicalAnswer_two_mul_omega_lt hγ

#print axioms canonicalAnswer_two_eq_unmarkedOrderType
#print axioms add_mem_unmarkedMaxima_iff
#print axioms valueIndex_add
#print axioms valueIndex_mul_nat
#print axioms wrapMulOmega_pattern
#print axioms mul_omega_lt_wrapMulOmega
#print axioms mul_omega_lt_coreBound
#print axioms canonicalAnswer_two_mul_omega_lt

end LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
