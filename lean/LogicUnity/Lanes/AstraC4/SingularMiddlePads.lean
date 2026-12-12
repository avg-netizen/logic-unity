import LogicUnity.Lanes.AstraC4.TwoStateSingularClassification
import LogicUnity.Lanes.AstraC4.SingularBinaryPlane
import LogicUnity.Lanes.AstraC4.EqualTritPads
import LogicUnity.Lanes.AstraC4.MiddlePadSubsetModel
import LogicUnity.Lanes.AstraC4.SingularPadAlphabet

/-! When exactly one binary minor is singular, two neighboring
trits have the same minor and share anchored mixed coefficients. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

/-- Binary zero singular and binary one regular: the common model on
trits zero and one uses the original affine columns and markers. -/
theorem singular_f_middle_zero_one_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (k j : ℕ) :
    PadModelFor I (k+j) 1 (fun e => zeroOneTrits (e.trits.headD 0))
      (regularMiddleTerms k j) (regularMiddleWord k) := by
  let D := fun c => (componentMinor I middle c).mulVecLin
  have hb := strict_persistent_twoState_middle_singular I hw h00 hs o middle hc persistent
  obtain ⟨_,fb,p,_,_,_,_⟩ := twoState_singular_binary_padding I hw h00 hs o middle hc hb (Or.inl hf)
  have ut : IsUnit (D .t) :=
    (Module.End.isUnit_iff _).mpr (twoState_minor_bijective_of_regular I o middle hc .t ht)
  have rel := componentMinor_linearRadix I o middle hc hw
  have eq : componentMinor I middle .d0 = componentMinor I middle .d1 := by
    have hh := zero_one_pad_eq_of_unit_t fb p.2 rel.f1 ut
    exact Matrix.mulVec_injective (funext fun x => LinearMap.congr_fun hh x)
  apply shared_middle_model_of_equal_pads I first last middle order hFirst hLast zeroOneTrits 1 _ k j
  dsimp only
  intro c allow
  fin_cases c
  · simpa [tritSym,eq] using And.intro fb (And.intro p.1 (And.intro p.2
      (show componentMinor I middle .d1 = componentMinor I middle .d1 from rfl)))
  · exact ⟨fb,p.1,p.2,rfl⟩
  · simp [zeroOneTrits] at allow

/-- Binary one singular and binary zero regular: the common model uses
trits one and two. This supplies the hypotheses for a different
certificate, not an exclusion by itself. -/
theorem singular_t_middle_one_two_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (k j : ℕ) :
    PadModelFor I (k+j) 1 (fun e => oneTwoTrits (e.trits.headD 0))
      (regularMiddleTerms k j) (regularMiddleWord k) := by
  let D := fun c => (componentMinor I middle c).mulVecLin
  have hb := strict_persistent_twoState_middle_singular I hw h00 hs o middle hc persistent
  obtain ⟨_,fb,p,_,_,_,_⟩ := twoState_singular_binary_padding I hw h00 hs o middle hc hb (Or.inr ht)
  have uf : IsUnit (D .f) :=
    (Module.End.isUnit_iff _).mpr (twoState_minor_bijective_of_regular I o middle hc .f hf)
  have rel := componentMinor_linearRadix I o middle hc hw
  have eq : componentMinor I middle .d2 = componentMinor I middle .d1 := by
    have hh := one_two_pad_eq_of_unit_f fb p.1 rel.t1 uf
    exact Matrix.mulVec_injective (funext fun x => LinearMap.congr_fun hh x)
  apply shared_middle_model_of_equal_pads I first last middle order hFirst hLast oneTwoTrits 1 _ k j
  dsimp only
  intro c allow
  fin_cases c
  · simp [oneTwoTrits] at allow
  · exact ⟨fb,p.1,p.2,rfl⟩
  · simpa [tritSym,eq] using And.intro fb (And.intro p.1 (And.intro p.2
      (show componentMinor I middle .d1 = componentMinor I middle .d1 from rfl)))

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singular_f_middle_zero_one_model
#print axioms LogicUnity.Lanes.AstraC4.singular_t_middle_one_two_model
