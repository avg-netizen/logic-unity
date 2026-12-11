import LogicUnity.Lanes.AstraC4.SingletonAffineModel
import LogicUnity.Lanes.AstraC4.SingletonFiltration

/-! Full affine mixed coefficients for the remaining ordered singleton layouts. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
open Matrix DifferenceSpace
noncomputable section

/-- In a matching–unequal–matching singleton layout, the full matrix coefficient
vanishes at the mixed thresholds `(a,b+1)`, including the affine column. -/
theorem ordered_homogeneous_split_middle_zero (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (a m b : ℕ) (size : a + m + b = 4)
    (lower : ∀ i : Fin 4, i.val < a → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (middle : ∀ i : Fin 4, a ≤ i.val → i.val < a + m → leading I .d1 (e i) (e i) = 0)
    (upper : ∀ i : Fin 4, a + m ≤ i.val → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (l r : List Bool) (hl : a ≤ l.count true) (hr : b + 1 ≤ r.count true) :
    bitTerm (I.mat .f) (I.mat .t - I.mat .f) l *
        I.eval (List.replicate m .d1) * bitTerm (I.mat .f) (I.mat .t - I.mat .f) r = 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← difference_word_apply, ← difference_word_apply]
  apply homogeneous_split_zero_of_leading I (List.replicate m .d1) a b _ x l r hl hr
  intro y left right hleft hright
  change word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin left
    ((I.eval (List.replicate m .d1)).submatrix Fin.castSucc Fin.castSucc *ᵥ
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin right y) = 0
  have h := ordered_split_middle_word_zero ht a m b 0 (by omega) lower middle
    (fun i hi _ => upper i hi) (fun i hi => by omega) y left right hleft hright
  simpa [AstraC3.linearWord, leading_eval, List.map_replicate, List.prod_replicate] using h

/-- The three remaining singleton layouts with a final matching interval have
mixed vanishing thresholds `(1,3)`, `(2,2)`, and `(1,2)`, respectively. -/
theorem ordered_split_offset_coefficient_zero (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (a m b : ℕ) (size : a + m + b = 4)
    (lower : ∀ i : Fin 4, i.val < a → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (middle : ∀ i : Fin 4, a ≤ i.val → i.val < a + m → leading I .d1 (e i) (e i) = 0)
    (upper : ∀ i : Fin 4, a + m ≤ i.val → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (suffix : List Sym) (l r : List Bool) (hl : a ≤ l.count true)
    (hr : b + 1 ≤ r.count true) :
    fullSplitCoefficient I (List.replicate m .d1) suffix l r = 0 := by
  have hz := ordered_homogeneous_split_middle_zero I e ht a m b size lower middle upper l r hl hr
  unfold fullSplitCoefficient
  calc
    _ = (I.mat .lmark *
        (bitTerm (I.mat .f) (I.mat .t - I.mat .f) l * I.eval (List.replicate m .d1) *
          bitTerm (I.mat .f) (I.mat .t - I.mat .f) r) * I.eval suffix) 0 (Fin.last 4) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hz]; simp

/-- The original weak-orientation hypotheses on an ordered matching–unequal–matching
layout give both affine coefficient bounds. An extra right difference removes the
offset; without that extra difference, the coefficient is independent of the suffix. -/
theorem ordered_singleton_mixed_coefficients (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (a m b : ℕ) (size : a + m + b = 4)
    (lower : ∀ i : Fin 4, i.val < a → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (unequal : ∀ i : Fin 4, a ≤ i.val → i.val < a + m →
      leading I .t (e i) (e i) ≠ leading I .f (e i) (e i))
    (upper : ∀ i : Fin 4, a + m ≤ i.val → leading I .t (e i) (e i) = leading I .f (e i) (e i)) :
    (∀ (suffix : List Sym) (l r : List Bool), a ≤ l.count true → b + 1 ≤ r.count true →
      fullSplitCoefficient I (List.replicate m .d1) suffix l r = 0) ∧
    (∀ (u v : List Sym) (l r : List Bool), a ≤ l.count true → b ≤ r.count true →
      fullSplitCoefficient I (List.replicate m .d1) u l r =
        fullSplitCoefficient I (List.replicate m .d1) v l r) := by
  have middle (i : Fin 4) (hi : a ≤ i.val) (hm : i.val < a + m) :
      leading I .d1 (e i) (e i) = 0 :=
    (ordered_unequal_diagonal_trits ht hw i (unequal i hi hm)).1
  have zero (x : V4) (l r : List Bool) (hl : a ≤ l.count true) (hr : b ≤ r.count true) :
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin l
        (AstraC3.linearWord I (List.replicate m .d1) *ᵥ
          word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin r x) = 0 := by
    have h := ordered_split_middle_word_zero ht a m b 0 (by omega) lower middle
      (fun i hi _ => upper i hi) (fun i hi => by omega) x l r hl hr
    simpa [AstraC3.linearWord, leading_eval, List.map_replicate, List.prod_replicate] using h
  constructor
  · exact fun s l r hl hr => fullSplitCoefficient_zero_of_leading I _ a b zero s l r hl hr
  · intro u v l r hl hr
    exact sub_eq_zero.mp (fullSplitCoefficient_gap_zero_of_leading I _ a b zero u v l r hl hr)

/-- The refined marked model for an actual matching–unequal–matching support.
Both mask cutoffs follow from the original weak orientation and ordered digits. -/
theorem singleton_affine_model_of_ordered_middle_pad (I : MatrixInterp 4)
    (e : Fin 4 ≃ Fin 4) (ht : DigitUpperIn I e) (hw : I.WeaklyOrients)
    (k j a m b : ℕ) (size : a + m + b = 4)
    (lower : ∀ i : Fin 4, i.val < a → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (unequal : ∀ i : Fin 4, a ≤ i.val → i.val < a + m →
      leading I .t (e i) (e i) ≠ leading I .f (e i) (e i))
    (upper : ∀ i : Fin 4, a + m ≤ i.val → leading I .t (e i) (e i) = leading I .f (e i) (e i)) :
    PadModelFor I (k+j) 0 (fun _ => true) (singletonAffineTerms k j a b)
      (singletonAffineWord k (List.replicate m .d1)) := by
  apply singleton_affine_model_of_leading_split I (List.replicate m .d1) k j a b
  intro x l r hl hr
  have middle (i : Fin 4) (hi : a ≤ i.val) (hm : i.val < a + m) :
      leading I .d1 (e i) (e i) = 0 :=
    (ordered_unequal_diagonal_trits ht hw i (unequal i hi hm)).1
  have h := ordered_split_middle_word_zero ht a m b 0 (by omega) lower middle
    (fun i hi _ => upper i hi) (fun i hi => by omega) x l r hl hr
  simpa [AstraC3.linearWord, leading_eval, List.map_replicate, List.prod_replicate] using h

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.ordered_homogeneous_split_middle_zero
#print axioms LogicUnity.Lanes.AstraC4.ordered_split_offset_coefficient_zero
#print axioms LogicUnity.Lanes.AstraC4.ordered_singleton_mixed_coefficients
#print axioms LogicUnity.Lanes.AstraC4.singleton_affine_model_of_ordered_middle_pad
