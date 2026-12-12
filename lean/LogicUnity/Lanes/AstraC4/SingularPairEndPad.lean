import LogicUnity.Lanes.AstraC4.PersistentPairEndPad
import LogicUnity.Lanes.AstraC4.SingletonMixedPadFCertificate
import LogicUnity.Lanes.AstraC4.SingletonMixedPadTCertificate

/-! Exactly one singular binary digit on a persistent end pair gives
three pad choices, including that singular binary letter itself. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

theorem persistent_f_singular_end_pair_pads (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (hf : (localDigit I o .f).det=0) (ht : (localDigit I o .t).det≠0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0) :
    ∀ i, EndPairPad I pair (PadZeroProfile.fZero.letter i) := by
  let D := fun c => (componentMinor I pair c).mulVecLin
  have hb := strict_persistent_twoState_middle_singular I hw h00 hs o pair hc persistent
  obtain ⟨_,fb,p,_,_,pf,_⟩ := twoState_singular_binary_padding I hw h00 hs o pair hc hb (Or.inl hf)
  have ut : IsUnit (D .t) :=
    (Module.End.isUnit_iff _).mpr (twoState_minor_bijective_of_regular I o pair hc .t ht)
  have rel := componentMinor_linearRadix I o pair hc hw
  have eq : D .d0=D .d1 := zero_one_pad_eq_of_unit_t fb p.2 rel.f1 ut
  have b : EndPairPad I pair .d1 := ⟨fb.eq,p.1,p.2⟩
  have a : EndPairPad I pair .d0 := by
    change D .f*D .d0=D .d0*D .f ∧ (D .t-D .f)*D .d0=0 ∧ D .d0*(D .t-D .f)=0
    rw [eq]
    exact b
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact ⟨rfl,(pf ht).1,(pf ht).2⟩

theorem persistent_t_singular_end_pair_pads (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (hf : (localDigit I o .f).det≠0) (ht : (localDigit I o .t).det=0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0) :
    ∀ i, EndPairPad I pair (PadZeroProfile.tZero.letter i) := by
  let D := fun c => (componentMinor I pair c).mulVecLin
  have hb := strict_persistent_twoState_middle_singular I hw h00 hs o pair hc persistent
  obtain ⟨ft,fb,p,_,_,_,pt⟩ := twoState_singular_binary_padding I hw h00 hs o pair hc hb (Or.inr ht)
  have uf : IsUnit (D .f) :=
    (Module.End.isUnit_iff _).mpr (twoState_minor_bijective_of_regular I o pair hc .f hf)
  have rel := componentMinor_linearRadix I o pair hc hw
  have eq : D .d2=D .d1 := one_two_pad_eq_of_unit_f fb p.1 rel.t1 uf
  have b : EndPairPad I pair .d1 := ⟨fb.eq,p.1,p.2⟩
  have c : EndPairPad I pair .d2 := by
    change D .f*D .d2=D .d2*D .f ∧ (D .t-D .f)*D .d2=0 ∧ D .d2*(D .t-D .f)=0
    rw [eq]
    exact b
  intro i
  fin_cases i
  · exact b
  · exact c
  · exact ⟨ft.eq,(pt hf).1,(pt hf).2⟩

def pairedEndPad (side : ZeroNeighborSide) (p q : PadZeroProfile) (i j : Fin 3) : List Sym :=
  match side with
  | .npnn=>[p.letter i,q.letter j]
  | .nnpn=>[q.letter i,p.letter j]

def pairedEndWord (side shape : ZeroNeighborSide) (p q : PadZeroProfile) (e : PadPoint) : List Sym :=
  singletonAffineWord shape.leftBits (pairedEndPad side p q (e.trits.getD 0 0) (e.trits.getD 1 0)) e

theorem qpn_persistent_profile_pad_model (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair middle last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (p q : PadZeroProfile) (zp : ∀ i, leading I (p.letter i) (middle 0) (middle 0)=0)
    (zq : ∀ j, EndPairPad I pair (q.letter j)) (shape : ZeroNeighborSide) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures shape) (pairedEndWord .npnn shape p q) := by
  unfold pairedEndWord
  apply end_pair_affine_model
  intro i j x l r hl hr
  simp only [pairedEndPad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact qpn_two_pad_zero I order (p.letter_digit i) (q.letter_digit j) (zp i) matchLast (zq j) x l r hl hr

theorem npq_persistent_profile_pad_model (I : MatrixInterp 4)
    (first middle : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle pair)
    (matchFirst : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (p q : PadZeroProfile) (zp : ∀ i, leading I (p.letter i) (middle 0) (middle 0)=0)
    (zq : ∀ j, EndPairPad I pair (q.letter j)) (shape : ZeroNeighborSide) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures shape) (pairedEndWord .nnpn shape p q) := by
  unfold pairedEndWord
  apply end_pair_affine_model
  intro i j x l r hl hr
  simp only [pairedEndPad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact npq_two_pad_zero I order (p.letter_digit j) (q.letter_digit i) (zp j) matchFirst (zq i) x l r hl hr

private theorem mixed_word_pad_model (I : MatrixInterp 4) (t : Bool)
    (M : PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .npnn)
      (pairedEndWord .npnn .npnn .regular (if t then .tZero else .fZero))) :
    PadModelFor I 5 2 (fun _=>true) singletonMixedPadFeatures (singletonMixedPadWord t) := by
  obtain ⟨C,proof⟩ := M
  refine ⟨C,?_⟩
  intro x hp ht hf
  have L : ∃ i j : Fin 3, x.trits=[i,j] := by
    cases h : x.trits with
    | nil=>simp [h] at ht
    | cons i rest=>cases rest with
      | nil=>simp [h] at ht
      | cons j rest=>
        have r : rest=[] := by simpa [h] using ht
        exact ⟨i,j,by simp [r]⟩
  obtain ⟨i,j,L⟩ := L
  have H := proof x hp ht hf
  cases t <;> simpa only [singletonMixedPadFeatures,zeroNeighborFeatures,ZeroNeighborSide.leftBits,
    ZeroNeighborSide.rightBits,singletonMixedPadWord,pairedEndWord,pairedEndPad,L,mixedPadSymbols,
    PadZeroProfile.letter,List.getD_cons_zero,List.getD_cons_succ,Bool.false_eq_true,if_false,if_true] using H

/-- C-R48's existing, checked two balances also eliminate the QPN
single-singular pair when the intervening unequal singleton is regular. -/
theorem no_strict_of_qpn_singular_pair_regular_middle (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (zP : ∀ i, leading I (PadZeroProfile.regular.letter i) (mid 0) (mid 0)=0)
    (t : Bool) (zQ : ∀ j, EndPairPad I pair ((if t then PadZeroProfile.tZero else .fZero).letter j)) :
    ∀ r, ¬I.StrictlyOrients r := by
  have M := mixed_word_pad_model I t
    (qpn_persistent_profile_pad_model I pair mid last order matchLast .regular _ zP zQ .npnn)
  cases t
  · exact no_strict_of_singleton_mixed_pad_f0_model I hw h00 M
  · exact no_strict_of_singleton_mixed_pad_t0_model I hw h00 M

theorem no_strict_of_persistent_qpn_single_singular_pair_regular_middle (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (unequal : leading I .t (mid 0) (mid 0)≠leading I .f (mid 0) (mid 0))
    (midF : leading I .f (mid 0) (mid 0)≠0)
    (midT : leading I .t (mid 0) (mid 0)≠0)
    (sing : ((localDigit I o .f).det=0 ∧ (localDigit I o .t).det≠0) ∨
      ((localDigit I o .f).det≠0 ∧ (localDigit I o .t).det=0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r hs
  have z : ∀ i, leading I (PadZeroProfile.regular.letter i) (mid 0) (mid 0)=0 := by
    obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I pair mid last order hw unequal
    cases p
    · exact zp
    · exact (midF (zp 2)).elim
    · exact (midT (zp 2)).elim
  rcases sing with ⟨hf,ht⟩|⟨hf,ht⟩
  · exact no_strict_of_qpn_singular_pair_regular_middle I hw h00 pair mid last order matchLast
      z false (persistent_f_singular_end_pair_pads I hw h00 hs o pair hc hf ht persistent) r hs
  · exact no_strict_of_qpn_singular_pair_regular_middle I hw h00 pair mid last order matchLast
      z true (persistent_t_singular_end_pair_pads I hw h00 hs o pair hc hf ht persistent) r hs

/-- The original binary-zero corank obstruction applies to any other
singleton of the actual pair. It is not inferred for binary one. -/
theorem singleton_binary_zero_regular_of_singular_pair (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o x : Fin 4) (different : ¬InClass I x o)
    (single : ∀ j, InClass I x j→j=x) (singular : (localDigit I o .f).det=0) :
    leading I .f x x≠0 := by
  intro Z
  have zero : (localDigit I x .f).det=0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero x
    intro j
    by_cases eq : j=x
    · subst j
      simp only [localDigit,localBlock,show InClass I x x from ⟨returns_refl I x,returns_refl I x⟩,
        true_and,if_true,Z]
    · have no : ¬InClass I x j := fun H=>eq (single j H)
      simp only [localDigit,localBlock,no,and_false,if_false,Matrix.one_apply_ne (Ne.symm eq)]
  exact ((strict_distinct_components_f_regular_or I hw h00 hs x o different).resolve_left
    (not_not_intro zero)) singular

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.persistent_f_singular_end_pair_pads
#print axioms LogicUnity.Lanes.AstraC4.persistent_t_singular_end_pair_pads
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_qpn_singular_pair_regular_middle
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_persistent_qpn_single_singular_pair_regular_middle
#print axioms LogicUnity.Lanes.AstraC4.singleton_binary_zero_regular_of_singular_pair
