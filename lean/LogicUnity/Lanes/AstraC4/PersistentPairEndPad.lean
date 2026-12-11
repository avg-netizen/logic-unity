import LogicUnity.Lanes.AstraC4.FinitePairEndPad
import LogicUnity.Lanes.AstraC4.SingletonZeroTritNeighborPad
import LogicUnity.Lanes.AstraC4.SingularMiddlePads

/-! Persistent regular end-pairs reuse the zero-trit matching-neighbor
affine model, for a different geometric reason. A trit on the end pair
annihilates its difference image before the middle pad is applied. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private theorem end_pad_diff_eq (I : MatrixInterp 4) :
    (leading I .t-leading I .f).mulVecLin =
      (leading I .t).mulVecLin-(leading I .f).mulVecLin := by
  apply LinearMap.ext
  intro y
  exact Matrix.sub_mulVec (leading I .t) (leading I .f) y

private theorem single_middle_minor_zero {I : MatrixInterp 4} {middle : Fin 1 ↪ Fin 4}
    {a : Sym} (z : leading I a (middle 0) (middle 0)=0) : componentMinor I middle a=0 := by
  ext i j
  fin_cases i
  fin_cases j
  exact z

abbrev EndPairPad (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) (a : Sym) : Prop :=
  let F := (componentMinor I pair .f).mulVecLin
  let E := (componentMinor I pair .t).mulVecLin-F
  let P := (componentMinor I pair a).mulVecLin
  F*P=P*F ∧ E*P=0 ∧ P*E=0

private theorem qpn_two_pad_zero (I : MatrixInterp 4)
    {pair : Fin 2 ↪ Fin 4} {middle last : Fin 1 ↪ Fin 4}
    (order : ThreeComponentOrder I pair middle last) {p q : Sym}
    (dp : IsDigit p) (dq : IsDigit q) (zp : leading I p (middle 0) (middle 0)=0)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (pad : EndPairPad I pair q)
    (x : V4) (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((leading I p * leading I q) *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
  let A : ThreeBlockFactor := some ⟨p,dp⟩
  let B : ThreeBlockFactor := some ⟨q,dq⟩
  have H := three_component_product_zero I pair middle last order ([B]++blockMask r)
    [A] (blockMask l)
    (fun y=>by
      simp only [block_action_append,blockMask_action,Module.End.mul_apply]
      simpa only [B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,Option.elim_some] using word_left_pad_zero _ _ _ pad.1 pad.2.2 r hr y)
    (fun y=>by simp [A,threeBlockAction,single_middle_minor_zero zp])
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I last matchLast y l hl) x
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  rw [end_pad_diff_eq,←Matrix.mulVec_mulVec]
  simpa only [A,B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Option.elim_some,Matrix.mulVecLin_apply] using H

private theorem npq_two_pad_zero (I : MatrixInterp 4)
    {first middle : Fin 1 ↪ Fin 4} {pair : Fin 2 ↪ Fin 4}
    (order : ThreeComponentOrder I first middle pair) {p q : Sym}
    (dp : IsDigit p) (dq : IsDigit q) (zp : leading I p (middle 0) (middle 0)=0)
    (matchFirst : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (pad : EndPairPad I pair q)
    (x : V4) (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((leading I q * leading I p) *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
  let A : ThreeBlockFactor := some ⟨p,dp⟩
  let B : ThreeBlockFactor := some ⟨q,dq⟩
  have H := three_component_product_zero I first middle pair order (blockMask r)
    [A] (blockMask l++[B])
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I first matchFirst y r hr)
    (fun y=>by simp [A,threeBlockAction,single_middle_minor_zero zp])
    (fun y=>by
      simp only [block_action_append,blockMask_action,Module.End.mul_apply]
      simpa only [B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,Option.elim_some] using word_right_pad_zero _ _ _ pad.1 pad.2.1 l hl y) x
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  rw [end_pad_diff_eq,←Matrix.mulVec_mulVec]
  simpa only [A,B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Option.elim_some,Matrix.mulVecLin_apply] using H

private theorem end_pair_affine_model (I : MatrixInterp 4) (shape : ZeroNeighborSide)
    (pad : Fin 3→Fin 3→List Sym)
    (zero : ∀ i j (x : V4) (l r : List Bool), 1≤l.count true → 1≤r.count true →
      word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
        ((I.eval (pad i j)).submatrix Fin.castSucc Fin.castSucc *ᵥ
          word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures shape)
      (fun e=>singletonAffineWord shape.leftBits (pad (e.trits.getD 0 0) (e.trits.getD 1 0)) e) := by
  refine ⟨fun k=>singletonAffineCoeff I (pad (k.1.getD 0 0) (k.1.getD 1 0)) k.2,?_⟩
  intro x hx _ _
  have bits : x.prefixBits.length=shape.leftBits+shape.rightBits := by cases shape <;> exact hx
  have eval := singleton_affine_eval_of_leading_splits I (pad (x.trits.getD 0 0) (x.trits.getD 1 0))
    shape.leftBits shape.rightBits [(1,1)]
    (fun c d mem v l r cl cr=>by
      have eq : (c,d)=(1,1) := List.mem_singleton.mp mem
      injection eq with hc hd
      subst c
      subst d
      exact zero _ _ v l r cl cr) x bits
  simpa only [zeroNeighborFeatures,valueOfTerms,List.map_map,Function.comp_def] using eval

theorem qpn_persistent_regular_pad_model (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair middle last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (profile : PadZeroProfile) (zp : ∀ i, leading I (profile.letter i) (middle 0) (middle 0)=0)
    (q : ∀ j, EndPairPad I pair (PadZeroProfile.regular.letter j)) (shape : ZeroNeighborSide) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures shape) (zeroTritNeighborWordAt .npnn shape profile) := by
  unfold zeroTritNeighborWordAt
  apply end_pair_affine_model
  intro i j x l r hl hr
  simp only [ZeroNeighborSide.tritPad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact qpn_two_pad_zero I order (profile.letter_digit i) (PadZeroProfile.regular.letter_digit j)
    (zp i) matchLast (q j) x l r hl hr

theorem npq_persistent_regular_pad_model (I : MatrixInterp 4)
    (first middle : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle pair)
    (matchFirst : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (profile : PadZeroProfile) (zp : ∀ i, leading I (profile.letter i) (middle 0) (middle 0)=0)
    (q : ∀ j, EndPairPad I pair (PadZeroProfile.regular.letter j)) (shape : ZeroNeighborSide) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures shape) (zeroTritNeighborWordAt .nnpn shape profile) := by
  unfold zeroTritNeighborWordAt
  apply end_pair_affine_model
  intro i j x l r hl hr
  simp only [ZeroNeighborSide.tritPad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact npq_two_pad_zero I order (profile.letter_digit j) (PadZeroProfile.regular.letter_digit i)
    (zp j) matchFirst (q i) x l r hl hr

theorem persistent_regular_end_pair_pads (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (hf : (localDigit I o .f).det≠0) (ht : (localDigit I o .t).det≠0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0) :
    ∀ i, EndPairPad I pair (PadZeroProfile.regular.letter i) :=
  persistent_two_state_ternary_annihilation I hw h00 hs o pair hc hf ht persistent

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_persistent_regular_pad_model
#print axioms LogicUnity.Lanes.AstraC4.npq_persistent_regular_pad_model
