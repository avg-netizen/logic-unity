-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws; 206 of 593 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnCanonicalValueLimit
import LogicUnity.CrossRepo.RnII3Canonical313
import LogicUnity.CrossRepo.RnUnmarkedCore313

/-! # RnCanonicalOrderTypeLaws

13 of the 29 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws:
`unmarkedMaxima_eq_canonicalRange`, `canonicalAnswer_two_add_indecomp`, `zero_mem_canonicalRange`, `addRange`,
`valueIndex_add`.
-/

namespace LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws

open OriginalProblems.Patterns Ordinal

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnII3Canonical313

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnUnmarkedCore313

open LogicUnity.CrossRepo.RnSerialCalibration

open LogicUnity.CrossRepo.RnHardWall

open LogicUnity.CrossRepo.RnCodedMinima

open Proofs.N61

open scoped Ordinal

private abbrev O := Ordinal.{0}

theorem unmarkedMaxima_eq_canonicalRange :
    unmarkedMaxima = canonicalRange 2 :=
  image_eq_canonicalRange

theorem canonicalAnswer_two_eq_unmarkedOrderType :
    canonicalAnswer 2 = unmarkedOrderType :=
  ((ii3_two_iff unmarkedOrderType).mp
    ((ii3_two_iff_complete_image unmarkedOrderType).mpr ⟨unmarkedMaxima_orderIso⟩)).symm

theorem canonicalAnswer_two_add_indecomp {γ : O} (hγ : γ < canonicalAnswer 2) :
    γ + canonicalAnswer 2 = canonicalAnswer 2 := by
  rw [canonicalAnswer_two_eq_unmarkedOrderType] at hγ ⊢
  exact unmarkedOrderType_add_indecomp hγ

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

end LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
