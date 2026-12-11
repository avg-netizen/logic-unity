import LogicUnity.Lanes.AstraC4.MiddlePairCore
import LogicUnity.Lanes.AstraC4.RegularMiddleSharedData

/-! A common marked model for a subset of trits with equal middle minors.
The binary-regular argument uses all three; a singular binary can
instead admit one of the neighboring two-trit alphabets. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

private theorem subset_middle_affine_eval (I : MatrixInterp 4)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (c : Fin 3) (k j : ℕ) (e : PadPoint) (hp : e.prefixBits.length = k+j)
    (comm : Commute (componentMinor I middle .f).mulVecLin
      (componentMinor I middle (tritSym c)).mulVecLin)
    (lp : ((componentMinor I middle .t).mulVecLin - (componentMinor I middle .f).mulVecLin) *
      (componentMinor I middle (tritSym c)).mulVecLin = 0)
    (rp : (componentMinor I middle (tritSym c)).mulVecLin *
      ((componentMinor I middle .t).mulVecLin - (componentMinor I middle .f).mulVecLin) = 0) :
    I.eval (singletonAffineWord k [tritSym c] e) 0 4 =
      valueOfTerms (singletonAffineCoeff I [tritSym c])
        (singletonJointAffineTerms k j [(2,1), (1,2)] e) := by
  apply singleton_affine_eval_of_leading_splits I [tritSym c] k j [(2,1), (1,2)] _ e hp
  have hd : IsDigit (tritSym c) := by fin_cases c <;> trivial
  intro a b mem x l q hl hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h
  · cases h
    simpa [AstraC3.linearWord, leading_eval] using
      middle_pair_right_pad_split_zero I first last middle order hFirst hLast (tritSym c) hd
        comm lp x l q hl hq
  · cases h
    simpa [AstraC3.linearWord, leading_eval] using
      middle_pair_left_pad_split_zero I first last middle order hFirst hLast (tritSym c) hd
        comm rp x l q hl hq

private theorem subset_middle_mixed_agree (I : MatrixInterp 4)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (a b : Fin 3) (he : componentMinor I middle (tritSym a) = componentMinor I middle (tritSym b))
    (l r s : List Bool) (hl : 1 ≤ l.count true) (hr : 1 ≤ r.count true) :
    singletonAffineCoeff I [tritSym a] (.tail s l r) =
      singletonAffineCoeff I [tritSym b] (.tail s l r) := by
  unfold singletonAffineCoeff
  apply fullSplitCoefficient_gap_agrees_of_leading I [tritSym a] [tritSym b] l r
  intro x
  let D := fun c => (leading I c).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  have z := three_component_middle_digit_difference_zero I first middle last order
    (blockMask r) (blockMask l) (tritSym a) (tritSym b)
    (by fin_cases a <;> trivial) (by fin_cases b <;> trivial) he
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I first hFirst y r hr)
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I last hLast y l hl) x
  change threeBlockAction D (blockMask l)
    ((D (tritSym a) - D (tritSym b)) (threeBlockAction D (blockMask r) x)) = 0 at z
  simp only [blockMask_action, LinearMap.sub_apply, map_sub] at z
  change word (D .f) ((leading I .t - leading I .f).mulVecLin) l
      ((I.eval [tritSym a]).submatrix Fin.castSucc Fin.castSucc *ᵥ
        word (D .f) ((leading I .t - leading I .f).mulVecLin) r x) =
    word (D .f) ((leading I .t - leading I .f).mulVecLin) l
      ((I.eval [tritSym b]).submatrix Fin.castSucc Fin.castSucc *ᵥ
        word (D .f) ((leading I .t - leading I .f).mulVecLin) r x)
  simpa [D, eqE, AstraC3.linearWord, leading_eval] using sub_eq_zero.mp z

private def subsetValue (I : MatrixInterp 4) (ref : Fin 3) : RegularMiddleKey → ℝ
  | .tagged c key => singletonAffineCoeff I [tritSym c] key
  | .shared s l r => singletonAffineCoeff I [tritSym ref] (.tail s l r)

/-- One shared affine model for any allowed alphabet of equal commuting
two-sided pads. No invertibility hypothesis appears in the model itself. -/
theorem shared_middle_model_of_equal_pads (I : MatrixInterp 4)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (allow : Fin 3 → Bool) (ref : Fin 3)
    (hpads : let D := fun c => (componentMinor I middle c).mulVecLin
      let E := D .t - D .f
      ∀ c, allow c = true → Commute (D .f) (D (tritSym c)) ∧
        E * D (tritSym c) = 0 ∧ D (tritSym c) * E = 0 ∧
        componentMinor I middle (tritSym c) = componentMinor I middle (tritSym ref))
    (k j : ℕ) :
    PadModelFor I (k+j) 1 (fun e => allow (e.trits.headD 0))
      (regularMiddleTerms k j) (regularMiddleWord k) := by
  refine ⟨subsetValue I ref, ?_⟩
  intro e hl _ ha
  let c := e.trits.headD 0
  obtain ⟨comm,ab,ba,eq⟩ := hpads c ha
  change I.eval (singletonAffineWord k [tritSym c] e) 0 4 = _
  rw [subset_middle_affine_eval I first last middle order hFirst hLast c k j e hl comm ab ba]
  unfold regularMiddleTerms valueOfTerms
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rcases t with ⟨key,w⟩
  change (w : ℝ)*singletonAffineCoeff I [tritSym c] key =
    (w : ℝ)*subsetValue I ref (regularMiddleKey c key)
  cases key with
  | offset l r => rfl
  | tail s l r =>
    by_cases h : 1 ≤ l.count true ∧ 1 ≤ r.count true
    · rw [regularMiddleKey,if_pos h]
      congr 1
      exact subset_middle_mixed_agree I first last middle order hFirst hLast c ref eq l r s h.1 h.2
    · rw [regularMiddleKey,if_neg h]
      rfl

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.shared_middle_model_of_equal_pads
