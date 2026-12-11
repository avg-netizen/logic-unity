import LogicUnity.Lanes.AstraC4.MatchingActualPairPad

/-! For an adjacent matching-neighbor pad, only the side facing
the finite pair's difference word has to annihilate that word. -/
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

theorem qpn_directional_two_pad_zero (I : MatrixInterp 4)
    {pair : Fin 2 ↪ Fin 4} {middle last : Fin 1 ↪ Fin 4}
    (order : ThreeComponentOrder I pair middle last) {p q : Sym}
    (dp : IsDigit p) (dq : IsDigit q) (zp : leading I p (middle 0) (middle 0)=0)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    
    (pad : let F := (componentMinor I pair .f).mulVecLin
      let E := (componentMinor I pair .t).mulVecLin-F
      let Q := (componentMinor I pair q).mulVecLin
      ∀ w, 1≤w.count true → Q*word F E w=0)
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
        mul_one,Option.elim_some,Module.End.mul_apply,LinearMap.zero_apply] using LinearMap.congr_fun (pad r hr) y)
    (fun y=>by simp [A,threeBlockAction,single_middle_minor_zero zp])
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I last matchLast y l hl) x
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  rw [end_pad_diff_eq,←Matrix.mulVec_mulVec]
  simpa only [A,B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Option.elim_some,Matrix.mulVecLin_apply] using H

theorem npq_directional_two_pad_zero (I : MatrixInterp 4)
    {first middle : Fin 1 ↪ Fin 4} {pair : Fin 2 ↪ Fin 4}
    (order : ThreeComponentOrder I first middle pair) {p q : Sym}
    (dp : IsDigit p) (dq : IsDigit q) (zp : leading I p (middle 0) (middle 0)=0)
    (matchFirst : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    
    (pad : let F := (componentMinor I pair .f).mulVecLin
      let E := (componentMinor I pair .t).mulVecLin-F
      let Q := (componentMinor I pair q).mulVecLin
      ∀ w, 1≤w.count true → word F E w*Q=0)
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
        mul_one,Option.elim_some,Module.End.mul_apply,LinearMap.zero_apply] using LinearMap.congr_fun (pad l hl) y) x
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  rw [end_pad_diff_eq,←Matrix.mulVec_mulVec]
  simpa only [A,B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Option.elim_some,Matrix.mulVecLin_apply] using H

private theorem right_pad_word_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F D P : Module.End ℝ V} (df : D*F=0) (dd : D*D=0) (dp : D*P=0)
    (w : List Bool) (h : 1≤w.count true) : word F D w*P=0 := by
  induction w with
  | nil=>simp at h
  | cons a u ih=>
    cases a
    · rw [word_cons,if_neg Bool.false_ne_true,mul_assoc,ih]
      · exact mul_zero _
      · simpa using h
    · cases u with
      | nil=>simpa only [word_cons,if_true,word_nil,mul_one] using dp
      | cons b u=>
        simp only [word_cons,if_true,←mul_assoc]
        cases b
        · simp only [Bool.false_eq_true,if_false,df,zero_mul]
        · simp only [if_true,dd,zero_mul]

private theorem left_pad_word_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F D P : Module.End ℝ V} (fd : F*D=0) (dd : D*D=0) (pd : P*D=0)
    (w : List Bool) (h : 1≤w.count true) : P*word F D w=0 := by
  induction w using List.reverseRecOn with
  | nil=>simp at h
  | append_singleton u a ih=>
    cases a
    · rw [word_append,←mul_assoc,ih]
      · exact zero_mul _
      · simpa [List.count_append] using h
    · rcases List.eq_nil_or_concat' u with rfl|⟨v,b,rfl⟩
      · simpa only [List.nil_append,word_cons,if_true,word_nil,mul_one] using pd
      · simp only [word_append,word_cons,if_true,word_nil,mul_one,mul_assoc]
        cases b
        · simp only [Bool.false_eq_true,if_false,fd,mul_zero]
        · simp only [if_true,dd,mul_zero]

private def binaryPad (i : Fin 3) : Sym := if i=0 then .f else .t
private theorem binaryPad_digit (i : Fin 3) : IsDigit (binaryPad i) := by
  unfold binaryPad
  split <;> trivial

theorem qpn_finite_directional_pad_model (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (a : PadZeroProfile) (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0)
    (van : let F := (componentMinor I pair .f).mulVecLin
      let D := (componentMinor I pair .t).mulVecLin-F
      F*D=0 ∧ D*D=0) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .npnn) (zeroNeighborWord .npnn a) := by
  let F := (componentMinor I pair .f).mulVecLin
  let D := (componentMinor I pair .t).mulVecLin-F
  have T : (componentMinor I pair .t).mulVecLin=F+D := by dsimp [D,F]; abel
  unfold zeroNeighborWord
  apply end_pair_affine_model
  intro i j x l r hl hr
  change word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((I.eval [a.letter i,binaryPad j]).submatrix Fin.castSucc Fin.castSucc *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0
  simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have pad : ∀ w, 1≤w.count true → (componentMinor I pair (binaryPad j)).mulVecLin*word F D w=0 := by
    intro w hw
    apply left_pad_word_zero van.1 van.2 _ w hw
    change (componentMinor I pair (binaryPad j)).mulVecLin*D=0
    by_cases e : j=0
    · simpa [binaryPad,e,F,D] using van.1
    · unfold binaryPad
      rw [if_neg e,T,add_mul,van.1,van.2,zero_add]
  exact qpn_directional_two_pad_zero I order (a.letter_digit i) (binaryPad_digit j)
    (za i) matchLast pad x l r hl hr

theorem npq_finite_directional_pad_model (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first mid pair)
    (matchFirst : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (a : PadZeroProfile) (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0)
    (van : let F := (componentMinor I pair .f).mulVecLin
      let D := (componentMinor I pair .t).mulVecLin-F
      D*F=0 ∧ D*D=0) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .nnpn) (zeroNeighborWord .nnpn a) := by
  let F := (componentMinor I pair .f).mulVecLin
  let D := (componentMinor I pair .t).mulVecLin-F
  have T : (componentMinor I pair .t).mulVecLin=F+D := by dsimp [D,F]; abel
  unfold zeroNeighborWord
  apply end_pair_affine_model
  intro i j x l r hl hr
  change word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((I.eval [binaryPad i,a.letter j]).submatrix Fin.castSucc Fin.castSucc *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0
  simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have pad : ∀ w, 1≤w.count true → word F D w*(componentMinor I pair (binaryPad i)).mulVecLin=0 := by
    intro w hw
    apply right_pad_word_zero van.1 van.2 _ w hw
    change D*(componentMinor I pair (binaryPad i)).mulVecLin=0
    by_cases e : i=0
    · simpa [binaryPad,e,F,D] using van.1
    · unfold binaryPad
      rw [if_neg e,T,mul_add,van.1,van.2,zero_add]
  exact npq_directional_two_pad_zero I order (a.letter_digit j) (binaryPad_digit i)
    (za j) matchFirst pad x l r hl hr

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_finite_directional_pad_model
#print axioms LogicUnity.Lanes.AstraC4.npq_finite_directional_pad_model
