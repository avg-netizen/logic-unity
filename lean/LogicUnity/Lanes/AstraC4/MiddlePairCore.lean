import LogicUnity.Lanes.AstraC4.ThreeComponentCore
import LogicUnity.Lanes.AstraC4.SingletonAffineModel

/-! Mixed coefficients of the middle pair, independent of the
certificates used to derive persistence and matching endpoints. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace
noncomputable section

/-- Two left differences and one right difference kill an interior-padded
word when the middle block's pad kills its difference on the right. -/
theorem middle_pair_right_pad_split_zero (I : MatrixInterp 4)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (a : Sym) (ha : IsDigit a)
    (comm : Commute (componentMinor I middle .f).mulVecLin (componentMinor I middle a).mulVecLin)
    (pad : ((componentMinor I middle .t).mulVecLin - (componentMinor I middle .f).mulVecLin) *
      (componentMinor I middle a).mulVecLin = 0)
    (x : V4) (left right : List Bool) (hLeft : 2 ≤ left.count true) (hRight : 1 ≤ right.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin left
      ((leading I a).mulVecLin
        (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin right x)) = 0 := by
  obtain ⟨u, v, rfl, hu, hv⟩ := split_difference_count left 1 1 hLeft
  let D := fun a => (leading I a).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  have z := three_component_product_zero I first middle last order
    (blockMask right) (blockMask v ++ [some ⟨a, ha⟩]) (blockMask u)
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I first hFirst y right hRight)
    (fun y => by
      simp only [block_action_append, blockMask_action, Module.End.mul_apply]
      simpa only [threeBlockAction, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some, Module.End.mul_apply]
        using word_right_pad_zero _ _ _ comm.eq pad v hv y)
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I last hLast y u hu) x
  simp only [block_action_append, blockMask_action, Module.End.mul_apply] at z
  rw [eqE]
  simpa only [word_append, threeBlockAction, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some, Module.End.mul_apply] using z

/-- One left difference and two right differences give the symmetric
interior bound when the pad kills the middle difference on the left. -/
theorem middle_pair_left_pad_split_zero (I : MatrixInterp 4)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (a : Sym) (ha : IsDigit a)
    (comm : Commute (componentMinor I middle .f).mulVecLin (componentMinor I middle a).mulVecLin)
    (pad : (componentMinor I middle a).mulVecLin *
      ((componentMinor I middle .t).mulVecLin - (componentMinor I middle .f).mulVecLin) = 0)
    (x : V4) (left right : List Bool) (hLeft : 1 ≤ left.count true) (hRight : 2 ≤ right.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin left
      ((leading I a).mulVecLin
        (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin right x)) = 0 := by
  obtain ⟨u, v, rfl, hu, hv⟩ := split_difference_count right 1 1 hRight
  let D := fun a => (leading I a).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  have z := three_component_product_zero I first middle last order
    (blockMask v) ([some ⟨a, ha⟩] ++ blockMask u) (blockMask left)
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I first hFirst y v hv)
    (fun y => by
      simp only [block_action_append, blockMask_action, Module.End.mul_apply]
      simpa only [threeBlockAction, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some, Module.End.mul_apply]
        using word_left_pad_zero _ _ _ comm.eq pad u hu y)
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I last hLast y left hLeft) x
  simp only [block_action_append, blockMask_action, Module.End.mul_apply] at z
  rw [eqE]
  simpa only [word_append, threeBlockAction, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some, Module.End.mul_apply] using z

/-- For a regular middle pair each of the three central trits admits
the same two-cut description, with its own affine coefficients. -/
theorem regular_middle_pair_joint_affine_eval (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (k j : ℕ) (c : Fin 3) :
    ∀ (e : PadPoint), e.prefixBits.length = k+j →
      I.eval (singletonAffineWord k [tritSym c] e) 0 4 =
        valueOfTerms (singletonAffineCoeff I [tritSym c])
          (singletonJointAffineTerms k j [(2,1), (1,2)] e) := by
  obtain ⟨comm, pl, pr⟩ :=
    persistent_two_state_ternary_annihilation I hw h00 hs o middle hc hf ht persistent c
  have digit : IsDigit (tritSym c) := by fin_cases c <;> trivial
  apply singleton_affine_eval_of_leading_splits I [tritSym c] k j [(2,1), (1,2)]
  intro a b mem x l q hl hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h
  · cases h
    simpa [AstraC3.linearWord, leading_eval] using
      middle_pair_right_pad_split_zero I first last middle order hFirst hLast (tritSym c) digit
        comm pl x l q hl hq
  · cases h
    simpa [AstraC3.linearWord, leading_eval] using
      middle_pair_left_pad_split_zero I first last middle order hFirst hLast (tritSym c) digit
        comm pr x l q hl hq

/-- In the regular middle pair, all three central trits give the same
leading coefficient for every pair of masks with a difference on each side.
This compares the full four-state word, not just its middle minor. -/
theorem regular_middle_pair_mixed_trits_agree (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (a b : Fin 3) (x : V4) (left right : List Bool)
    (hl : 1 ≤ left.count true) (hr : 1 ≤ right.count true) :
    let F := (leading I .f).mulVecLin
    let E := (leading I .t - leading I .f).mulVecLin
    word F E left ((leading I (tritSym a)).mulVecLin (word F E right x)) =
      word F E left ((leading I (tritSym b)).mulVecLin (word F E right x)) := by
  let D := fun c => (leading I c).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  obtain ⟨_, _, _, b0, c0, _, _, _⟩ :=
    persistent_two_state_component_structure I hw h00 hs o middle hc hf ht persistent
  have to0 (c : Fin 3) : componentMinor I middle (tritSym c) = componentMinor I middle .d0 := by
    fin_cases c
    · rfl
    · exact b0
    · exact c0
  have z := three_component_middle_digit_difference_zero I first middle last order
    (blockMask right) (blockMask left) (tritSym a) (tritSym b)
    (by fin_cases a <;> trivial) (by fin_cases b <;> trivial)
    ((to0 a).trans (to0 b).symm)
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I first hFirst y right hr)
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I last hLast y left hl) x
  change threeBlockAction D (blockMask left)
    ((D (tritSym a) - D (tritSym b)) (threeBlockAction D (blockMask right) x)) = 0 at z
  simp only [blockMask_action, LinearMap.sub_apply, map_sub] at z
  simp only [eqE]
  exact sub_eq_zero.mp z

/-- The regular middle pair shares its anchored mixed coefficients
across all three trit pads. The coefficients use the original
affine columns and right marker, not just the middle minor. -/
theorem regular_middle_pair_mixed_tail_agree (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (a b : Fin 3) (left right : List Bool)
    (hl : 1 ≤ left.count true) (hr : 1 ≤ right.count true) (u v : List Sym) :
    fullSplitCoefficient I [tritSym a] u left right - fullSplitCoefficient I [tritSym a] v left right =
      fullSplitCoefficient I [tritSym b] u left right - fullSplitCoefficient I [tritSym b] v left right := by
  apply fullSplitCoefficient_gap_agrees_of_leading I [tritSym a] [tritSym b] left right _ u v
  intro x
  let F := (leading I .f).mulVecLin
  let E := (leading I .t - leading I .f).mulVecLin
  change word F E left ((I.eval [tritSym a]).submatrix Fin.castSucc Fin.castSucc *ᵥ word F E right x) =
    word F E left ((I.eval [tritSym b]).submatrix Fin.castSucc Fin.castSucc *ᵥ word F E right x)
  simpa [F, E, AstraC3.linearWord, leading_eval] using
    regular_middle_pair_mixed_trits_agree I hw h00 hs first last middle order o hc hf ht hFirst hLast persistent a b x
      left right hl hr

end
end LogicUnity.Lanes.AstraC4
