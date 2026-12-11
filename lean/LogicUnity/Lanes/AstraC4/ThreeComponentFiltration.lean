import LogicUnity.Lanes.AstraC4.TwoPlusTwoExclusion

/-! Products on three actual leading blocks, numbered in matrix application order. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

/-- A digit moves a column only to a block with equal or larger level.
The block numbered zero is the first one removed by right-to-left application. -/
structure ThreeComponentOrder (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4) where
  level : Fin 4 → Fin 3
  first_iff : ∀ i, level i = 0 ↔ i ∈ Set.range first
  middle_iff : ∀ i, level i = 1 ↔ i ∈ Set.range middle
  last_iff : ∀ i, level i = 2 ↔ i ∈ Set.range last
  zero : ∀ a, IsDigit a → ∀ i j, level i < level j → leading I a i j = 0

/-- `none` denotes a difference and `some` a leading digit. -/
abbrev ThreeBlockFactor := Option {a : Sym // IsDigit a}

abbrev threeBlockAction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym → Module.End ℝ V) (s : List ThreeBlockFactor) : Module.End ℝ V :=
  (s.map fun f => f.elim (D .t - D .f) (fun a => D a.val)).prod

private theorem three_block_stage (I : MatrixInterp 4)
    (level : Fin 4 → Fin 3) (hz : ∀ a, IsDigit a → ∀ i j, level i < level j → leading I a i j = 0)
    {n : ℕ} (e : Fin n ↪ Fin 4) (k : Fin 3) (fiber : ∀ i, level i = k ↔ i ∈ Set.range e)
    (s : List ThreeBlockFactor) (x : V4) (active : ∀ i, level i < k → x i = 0) :
    let D := fun a => (leading I a).mulVecLin
    let L := fun a => (componentMinor I e a).mulVecLin
    (∀ i, level i < k → threeBlockAction D s x i = 0) ∧
      componentProject e (threeBlockAction D s x) = threeBlockAction L s (componentProject e x) := by
  let D := fun a => (leading I a).mulVecLin
  let L := fun a => (componentMinor I e a).mulVecLin
  have step (a : Sym) (ha : IsDigit a) (v : V4) (hv : ∀ i, level i < k → v i = 0) :
      (∀ i, level i < k → D a v i = 0) ∧ componentProject e (D a v) = L a (componentProject e v) := by
    constructor
    · intro i hi
      change ∑ j, leading I a i j * v j = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : level j < k
      · rw [hv j hj, mul_zero]
      · rw [hz a ha i j (lt_of_lt_of_le hi (le_of_not_gt hj)), zero_mul]
    · funext i
      change ∑ j, leading I a (e i) j * v j = ∑ j, leading I a (e i) (e j) * v (e j)
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro j hj
        have ne := mt (fiber j).mp hj
        rcases lt_or_gt_of_ne ne with lo | hi
        · rw [hv j lo, mul_zero]
        · have eq := (fiber (e i)).mpr ⟨i, rfl⟩
          rw [hz a ha _ _ (eq ▸ hi : level (e i) < level j), zero_mul]
      · intro j
        rfl
  change (∀ i, level i < k → threeBlockAction D s x i = 0) ∧
    componentProject e (threeBlockAction D s x) = threeBlockAction L s (componentProject e x)
  induction s with
  | nil => exact ⟨active, rfl⟩
  | cons f s ih =>
    let v := threeBlockAction D s x
    rcases ih with ⟨hv, proj⟩
    cases f with
    | some a =>
      exact ⟨(step a.val a.prop v hv).1, ((step a.val a.prop v hv).2).trans
        (congrArg (L a.val) proj)⟩
    | none =>
      obtain ⟨ht, pt⟩ := step .t trivial v hv
      obtain ⟨hf, pf⟩ := step .f trivial v hv
      constructor
      · intro i hi
        exact sub_eq_zero.mpr ((ht i hi).trans (hf i hi).symm)
      · change componentProject e (D .t v - D .f v) = _
        rw [map_sub, pt, pf]
        change L .t (componentProject e v) - L .f (componentProject e v) = _
        rw [show componentProject e v = _ from proj]
        rfl

/-- Three consecutive segments clear the three levels. Each local hypothesis
uses the actual principal minors and only the corresponding segment. -/
theorem three_component_product_zero (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (right center left : List ThreeBlockFactor)
    (hR : ∀ v, threeBlockAction (fun a => (componentMinor I first a).mulVecLin) right v = 0)
    (hC : ∀ v, threeBlockAction (fun a => (componentMinor I middle a).mulVecLin) center v = 0)
    (hL : ∀ v, threeBlockAction (fun a => (componentMinor I last a).mulVecLin) left v = 0)
    (x : V4) :
    threeBlockAction (fun a => (leading I a).mulVecLin) (left ++ center ++ right) x = 0 := by
  let D := fun a => (leading I a).mulVecLin
  have advance {d : ℕ} (e : Fin d ↪ Fin 4) (k : Fin 3)
      (fiber : ∀ i, order.level i = k ↔ i ∈ Set.range e) (s : List ThreeBlockFactor)
      (v : V4) (active : ∀ i, order.level i < k → v i = 0)
      (kill : ∀ y, threeBlockAction (fun a => (componentMinor I e a).mulVecLin) s y = 0) :
      ∀ i, order.level i ≤ k → threeBlockAction D s v i = 0 := by
    obtain ⟨stays, eq⟩ := three_block_stage I order.level order.zero e k fiber s v active
    rw [kill] at eq
    intro i hi
    rcases hi.lt_or_eq with h | h
    · exact stays i h
    · obtain ⟨j, rfl⟩ := (fiber i).mp h
      exact congrFun eq j
  have r := advance first 0 order.first_iff right x (by intro i h; omega) hR
  have c := advance middle 1 order.middle_iff center _ (fun i hi => r i (by omega)) hC
  have t := advance last 2 order.last_iff left _ (fun i hi => c i (by omega)) hL
  funext i
  simpa only [D, Pi.zero_apply, threeBlockAction, List.map_append, List.prod_append, Module.End.mul_apply]
    using t i (by omega)

private def blockMask (w : List Bool) : List ThreeBlockFactor :=
  w.map fun b => if b then none else some ⟨.f, trivial⟩

private theorem blockMask_action {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym → Module.End ℝ V) (w : List Bool) :
    threeBlockAction D (blockMask w) = word (D .f) (D .t - D .f) w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact congrArg (D .f * ·) ih
    · exact congrArg ((D .t - D .f) * ·) ih

private theorem split_difference_count (w : List Bool) (k l : ℕ) (h : k + l ≤ w.count true) :
    ∃ u v, w = u ++ v ∧ k ≤ u.count true ∧ l ≤ v.count true := by
  induction w generalizing k with
  | nil =>
    simp at h
    exact ⟨[], [], rfl, by simp [h.1], by simp [h.2]⟩
  | cons b w ih =>
    cases k with
    | zero => exact ⟨[], b :: w, rfl, by simp, by simpa using h⟩
    | succ k =>
      cases b with
      | false =>
        obtain ⟨u, v, rfl, hu, hv⟩ := ih (k + 1) (by simpa using h)
        exact ⟨false :: u, v, rfl, by simpa using hu, hv⟩
      | true =>
        obtain ⟨u, v, rfl, hu, hv⟩ := ih k (by simp at h; omega)
        exact ⟨true :: u, v, rfl, by simpa using hu, hv⟩

private theorem block_action_append {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym → Module.End ℝ V) (s t : List ThreeBlockFactor) :
    threeBlockAction D (s ++ t) = threeBlockAction D s * threeBlockAction D t := by
  simp [threeBlockAction, List.prod_append]

/-- The three local thresholds add, with an arbitrary left pad on the last
block and an arbitrary right pad on the first. -/
theorem three_component_padded_word_zero (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last) (left right : List ThreeBlockFactor)
    (k c t : ℕ)
    (hR : let D := fun a => (componentMinor I first a).mulVecLin
      ∀ x w, k ≤ List.count true w → word (D .f) (D .t - D .f) w (threeBlockAction D right x) = 0)
    (hC : let D := fun a => (componentMinor I middle a).mulVecLin
      ∀ x w, c ≤ List.count true w → word (D .f) (D .t - D .f) w x = 0)
    (hL : let D := fun a => (componentMinor I last a).mulVecLin
      ∀ x w, t ≤ List.count true w → threeBlockAction D left (word (D .f) (D .t - D .f) w x) = 0)
    (x : V4) (w : List Bool) (hw : k + c + t ≤ w.count true) :
    let D := fun a => (leading I a).mulVecLin
    threeBlockAction D left (word (D .f) (leading I .t - leading I .f).mulVecLin w
      (threeBlockAction D right x)) = 0 := by
  obtain ⟨u, tail, rfl, hu, htail⟩ := split_difference_count w t (c + k) (by omega)
  obtain ⟨v, z, rfl, hv, hz⟩ := split_difference_count tail c k htail
  let D := fun a => (leading I a).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro x
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) x
  have H := three_component_product_zero I first middle last order
    (blockMask z ++ right) (blockMask v) (left ++ blockMask u)
    (fun y => by simpa only [block_action_append, blockMask_action, Module.End.mul_apply] using hR y z hz)
    (fun y => by simpa only [blockMask_action] using hC y v hv)
    (fun y => by simpa only [block_action_append, blockMask_action, Module.End.mul_apply] using hL y u hu) x
  dsimp only
  rw [eqE]
  simpa only [D, block_action_append, blockMask_action, word_append, Module.End.mul_apply] using H

private theorem matching_singleton_word_zero (I : MatrixInterp 4) (e : Fin 1 ↪ Fin 4)
    (agrees : leading I .t (e 0) (e 0) = leading I .f (e 0) (e 0))
    (x : Fin 1 → ℝ) (w : List Bool) (count : 1 ≤ w.count true) :
    word (componentMinor I e .f).mulVecLin
      ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin) w x = 0 := by
  have eq : componentMinor I e .t = componentMinor I e .f := by
    ext i j
    fin_cases i
    fin_cases j
    exact agrees
  rw [eq, sub_self]
  simpa only [Module.End.one_apply] using word_right_pad_zero _ _ (1 : Module.End ℝ (Fin 1 → ℝ))
    (by rw [mul_one, one_mul]) (by rw [zero_mul]) w count x

private theorem three_components_right_pad_bound (I : MatrixInterp 4)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (a : Sym) (ha : IsDigit a)
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (comm : Commute (componentMinor I first .f).mulVecLin (componentMinor I first a).mulVecLin)
    (pad : TwoSidedPad ((componentMinor I first .t).mulVecLin - (componentMinor I first .f).mulVecLin)
      (componentMinor I first a).mulVecLin)
    (x : V4) (w : List Bool) (count : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin x) = 0 := by
  have z := three_component_padded_word_zero I first middle last order [] [some ⟨a, ha⟩] 1 1 1
    (fun v u hu => by
      simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Option.elim_some] using word_right_pad_zero _ _ _ comm.eq pad.1 u hu v)
    (matching_singleton_word_zero I middle hMiddle)
    (fun v u hu => by
      simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply] using
        matching_singleton_word_zero I last hLast v u hu)
    x w count
  simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Module.End.one_apply, mul_one, Option.elim_some] using z

/-- A persistent pair at the first block reached by matrix application,
followed by two matching singletons, cannot support a strict rule. -/
private theorem no_strict_of_rightmost_persistent_pair_matching_singletons (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range first)
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have bound (a : Sym) (ha : IsDigit a)
      (comm : Commute (componentMinor I first .f).mulVecLin (componentMinor I first a).mulVecLin)
      (pad : TwoSidedPad ((componentMinor I first .t).mulVecLin - (componentMinor I first .f).mulVecLin)
        (componentMinor I first a).mulVecLin) :=
    three_components_right_pad_bound I first middle last order a ha hMiddle hLast comm pad
  rcases strict_persistent_two_state_trit_or_binary_pad I hw h00 hs o first hc persistent with trits | binary
  · exact no_strict_of_source_padded_bit_model I hw h00
      (pad_bit_model_of_single_trit I 5 2 (fun c => bound _ (by fin_cases c <;> trivial) (trits c).1 (trits c).2)) r hs
  · obtain ⟨b, comm, pad⟩ := binary
    cases b
    · exact no_strict_of_source_binary_padded_bit_model I hw h00
        (pad_bit_model_of_fixed_binary_zero I 6 2 (bound .f trivial comm pad)) r hs
    · exact no_strict_of_source_binary_one_padded_bit_model I hw h00
        (pad_bit_model_of_fixed_binary_digit I true 6 2 (bound .t trivial comm pad)) r hs

/-- The two-state block at the right of an ordered `2+1+1` support is
excluded when both singleton blocks have matching binary diagonals. -/
theorem no_strict_of_rightmost_pair_matching_singletons (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range first)
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases p : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0
  · exact no_strict_of_rightmost_persistent_pair_matching_singletons I hw h00 first middle last
      order o hc hMiddle hLast p r hs
  · apply strict_dim4_infinite_bitDegree I hw h00 hs
    refine ⟨4, bitDegree_of_leading_word_zero I 4 ?_⟩
    intro w count
    apply LinearMap.ext
    intro x
    have z := three_component_padded_word_zero I first middle last order [] [] 2 1 1
      (fun v u hu => by
        simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
          LinearMap.zero_apply] using
          LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o first hc p u hu) v)
      (matching_singleton_word_zero I middle hMiddle)
      (fun v u hu => by
        simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply] using
          matching_singleton_word_zero I last hLast v u hu)
      x w count
    simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
      LinearMap.zero_apply] using z

/-- The two-state block at the left of an ordered `2+1+1` support is
excluded when both singleton blocks have matching binary diagonals. -/
theorem no_strict_of_leftmost_pair_matching_singletons (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have firstZero (v : Fin 1 → ℝ) (u : List Bool) (hu : 1 ≤ u.count true) :
      word (componentMinor I first .f).mulVecLin
        ((componentMinor I first .t).mulVecLin - (componentMinor I first .f).mulVecLin) u
          (threeBlockAction (fun a => (componentMinor I first a).mulVecLin) [] v) = 0 :=
    matching_singleton_word_zero I first hFirst _ u hu
  by_cases p : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0
  · have bound (a : Sym) (ha : IsDigit a)
        (comm : Commute (componentMinor I last .f).mulVecLin (componentMinor I last a).mulVecLin)
        (pad : TwoSidedPad ((componentMinor I last .t).mulVecLin - (componentMinor I last .f).mulVecLin)
          (componentMinor I last a).mulVecLin) (x : V4) (w : List Bool) (count : 2 < w.count true) :
        (leading I a).mulVecLin
          (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x) = 0 := by
      have z := three_component_padded_word_zero I first middle last order [some ⟨a, ha⟩] [] 1 1 1
        firstZero (matching_singleton_word_zero I middle hMiddle)
        (fun v u hu => by
          simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, Option.elim_some] using word_left_pad_zero _ _ _ comm.eq pad.2 u hu v)
        x w count
      simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Module.End.one_apply, mul_one, Option.elim_some] using z
    rcases strict_persistent_two_state_trit_or_binary_pad I hw h00 hs o last hc p with trits | binary
    · exact no_strict_of_sink_padded_bit_model I hw h00
        (sink_pad_model_of_trit_word_zero I 5 2 (fun c => bound _ (by fin_cases c <;> trivial) (trits c).1 (trits c).2)) r hs
    · obtain ⟨b, comm, pad⟩ := binary
      have model := sink_pad_model_of_left_context I 6 0 2 (fun _ => binWord [b]) (by
        intro c _ x w count
        have z := bound _ (by cases b <;> trivial) comm pad x w count
        cases b <;> simpa [binWord, AstraC3.linearWord, leading, MatrixInterp.eval] using z)
      cases b
      · exact no_strict_of_sink_left_binary_zero_bit_model I hw h00 model r hs
      · exact no_strict_of_sink_left_binary_one_bit_model I hw h00 model r hs
  · apply strict_dim4_infinite_bitDegree I hw h00 hs
    refine ⟨4, bitDegree_of_leading_word_zero I 4 ?_⟩
    intro w count
    apply LinearMap.ext
    intro x
    have z := three_component_padded_word_zero I first middle last order [] [] 1 1 2
      firstZero (matching_singleton_word_zero I middle hMiddle)
      (fun v u hu => by
        simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
          LinearMap.zero_apply] using
          LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o last hc p u hu) v)
      x w count
    simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
      LinearMap.zero_apply] using z

end
end LogicUnity.Lanes.AstraC4
