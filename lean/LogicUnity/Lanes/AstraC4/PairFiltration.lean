import LogicUnity.Lanes.AstraC4.ThreeComponentFiltration
import LogicUnity.Lanes.AstraC4.SplitPrefixBitModel

/-! Necessary conditions and interior padding for the remaining `2+1+1` supports. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  Matrix DifferenceSpace

noncomputable section

/-- The last singleton in matrix application order is a source singleton in
the digit-support convention used by the marked visibility theorem. -/
theorem three_component_last_singleton_source (I : MatrixInterp 4) {n m : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last) : SourceSingleton I (last 0) := by
  intro a ha i hi
  apply order.zero a ha i (last 0)
  have hlast : order.level (last 0) = 2 := (order.last_iff _).mpr ⟨0, rfl⟩
  have hne : order.level i ≠ 2 := by
    intro h
    obtain ⟨j, rfl⟩ := (order.last_iff i).mp h
    fin_cases j
    exact hi rfl
  omega

/-- The first singleton in matrix application order is a sink singleton. -/
theorem three_component_first_singleton_sink (I : MatrixInterp 4) {n m : ℕ}
    (first : Fin 1 ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin n ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last) : SinkSingleton I (first 0) := by
  intro a ha j hj
  apply order.zero a ha (first 0) j
  have hfirst : order.level (first 0) = 0 := (order.first_iff _).mpr ⟨0, rfl⟩
  have hne : order.level j ≠ 0 := by
    intro h
    obtain ⟨i, rfl⟩ := (order.first_iff j).mp h
    fin_cases i
    exact hj rfl
  omega

/-- Strictness forces the terminal singleton's binary diagonals to agree;
this is a consequence, not an additional layout assumption. -/
theorem strict_three_component_last_singleton_matching (I : MatrixInterp 4) {n m : ℕ}
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last) :
    leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0) :=
  sourceSingleton_binary_eq I (last 0)
    (three_component_last_singleton_source I first middle last order) h00 hw hs

/-- A strict rightmost-pair layout must have unequal binary diagonals on
the intervening singleton. The terminal singleton already matches. -/
theorem strict_rightmost_pair_middle_unequal (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range first) :
    leading I .t (middle 0) (middle 0) ≠ leading I .f (middle 0) (middle 0) := by
  intro hm
  exact no_strict_of_rightmost_pair_matching_singletons I hw h00 first middle last order o hc
    hm (strict_three_component_last_singleton_matching I hw h00 hs first middle last order) r hs

/-- In that residual, some digit has a genuine entry from the terminal
singleton row into the intervening singleton column. -/
theorem strict_rightmost_pair_singleton_link (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range first) :
    ∃ a, IsDigit a ∧ 0 < leading I a (last 0) (middle 0) := by
  by_contra! h
  have zero (a : Sym) (ha : IsDigit a) : leading I a (last 0) (middle 0) = 0 :=
    le_antisymm (h a ha) (I.nonneg a (last 0).castSucc (middle 0).castSucc)
  have source : SourceSingleton I (middle 0) := by
    intro a ha i hi
    by_cases hlast : order.level i = 2
    · obtain ⟨j, rfl⟩ := (order.last_iff i).mp hlast
      fin_cases j
      exact zero a ha
    · have hmid : order.level i ≠ 1 := by
        intro heq
        obtain ⟨j, rfl⟩ := (order.middle_iff i).mp heq
        fin_cases j
        exact hi rfl
      apply order.zero a ha i (middle 0)
      have hm : order.level (middle 0) = 1 := (order.middle_iff _).mpr ⟨0, rfl⟩
      omega
  exact strict_rightmost_pair_middle_unequal I hw h00 hs first middle last order o hc
    (sourceSingleton_binary_eq I (middle 0) source h00 hw hs)

/-- A nonpersistent middle pair and matching first singleton give a finite
ambient difference bound. Strictness itself supplies the matching last singleton. -/
theorem no_strict_of_middle_pair_nonpersistent_matching_first (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have hLast := strict_three_component_last_singleton_matching I hw h00 hs first middle last order
  apply strict_dim4_infinite_bitDegree I hw h00 hs
  refine ⟨4, bitDegree_of_leading_word_zero I 4 ?_⟩
  intro w count
  apply LinearMap.ext
  intro x
  have z := three_component_padded_word_zero I first middle last order [] [] 1 2 1
    (fun v u hu => by
      simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply] using
        matching_singleton_word_zero I first hFirst v u hu)
    (fun v u hu => LinearMap.congr_fun
      (two_state_minor_word_zero_of_nonpersistent I o middle hc finite u hu) v)
    (fun v u hu => by
      simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply] using
        matching_singleton_word_zero I last hLast v u hu)
    x w count
  simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
    LinearMap.zero_apply] using z

/-- A right digit that vanishes on the first singleton clears that block
without spending a binary difference. The other two local bounds then add. -/
theorem three_component_zero_first_pad_word_zero (I : MatrixInterp 4) {n m : ℕ}
    (first : Fin 1 ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin n ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (a : Sym) (ha : IsDigit a) (pad : leading I a (first 0) (first 0) = 0)
    (c t : ℕ)
    (hC : let D := fun a => (componentMinor I middle a).mulVecLin
      ∀ x w, c ≤ List.count true w → word (D .f) (D .t - D .f) w x = 0)
    (hL : let D := fun a => (componentMinor I last a).mulVecLin
      ∀ x w, t ≤ List.count true w → word (D .f) (D .t - D .f) w x = 0)
    (x : V4) (w : List Bool) (count : c + t ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin x) = 0 := by
  have minor : componentMinor I first a = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact pad
  have z := three_component_padded_word_zero I first middle last order [] [some ⟨a, ha⟩] 0 c t
    (fun v u _ => by
      simp only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Option.elim_some, minor, Matrix.mulVecLin_zero, LinearMap.zero_apply, map_zero])
    hC
    (fun v u hu => by
      simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply] using hL v u hu)
    x w (by omega)
  simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Option.elim_some, Module.End.one_apply] using z

/-- A nonpersistent middle pair excludes strictness with either kind of
binary diagonal on the first singleton. An unequal singleton supplies a
zero trit or zero binary pad, and the last singleton matches automatically. -/
theorem no_strict_of_middle_pair_nonpersistent (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0)
  · exact no_strict_of_middle_pair_nonpersistent_matching_first I hw h00 first last middle
      order o hc hFirst finite r hs
  have hLast := strict_three_component_last_singleton_matching I hw h00 hs first middle last order
  have bound (a : Sym) (ha : IsDigit a) (zero : leading I a (first 0) (first 0) = 0)
      (x : V4) (w : List Bool) (count : 2 < w.count true) :
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
        ((leading I a).mulVecLin x) = 0 :=
    three_component_zero_first_pad_word_zero I first middle last order a ha zero 2 1
      (fun v u hu => LinearMap.congr_fun
        (two_state_minor_word_zero_of_nonpersistent I o middle hc finite u hu) v)
      (matching_singleton_word_zero I last hLast) x w (by omega)
  by_cases hf : leading I .f (first 0) (first 0) = 0
  · exact no_strict_of_source_binary_padded_bit_model I hw h00
      (pad_bit_model_of_fixed_binary_zero I 6 2 (bound .f trivial hf)) r hs
  by_cases ht : leading I .t (first 0) (first 0) = 0
  · exact no_strict_of_source_binary_one_padded_bit_model I hw h00
      (pad_bit_model_of_fixed_binary_digit I true 6 2 (bound .t trivial ht)) r hs
  obtain ⟨hb, htwo, hzero⟩ := sinkSingleton_unequal_ternary I (first 0)
    (three_component_first_singleton_sink I first middle last order) hw hFirst
  apply no_strict_of_source_padded_bit_model I hw h00 _ r hs
  apply pad_bit_model_of_single_trit I 5 2
  intro a
  apply bound _ (by fin_cases a <;> trivial)
  fin_cases a
  · exact hzero ht
  · exact hb
  · exact htwo hf

/-- Every strict interpretation with an ordered middle two-state component
has persistent differences on that actual component, without extra singleton
matching assumptions. -/
theorem strict_middle_pair_persistent (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle) :
    ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0 := by
  by_contra finite
  exact no_strict_of_middle_pair_nonpersistent I hw h00 first last middle order o hc finite r hs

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

/-- The middle trit is always a commuting two-sided pad on a persistent
two-state component, including both singular-binary alternatives. -/
theorem strict_persistent_pair_middle_pad (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    Commute (componentMinor I e .f).mulVecLin (componentMinor I e .d1).mulVecLin ∧
      TwoSidedPad ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin)
        (componentMinor I e .d1).mulVecLin := by
  by_cases reg : (localDigit I o .f).det ≠ 0 ∧ (localDigit I o .t).det ≠ 0
  · exact persistent_two_state_ternary_annihilation I hw h00 hs o e hc reg.1 reg.2 persistent 1
  · have singular : (localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0 := by
      by_cases hf : (localDigit I o .f).det = 0
      · exact Or.inl hf
      · exact Or.inr (not_not.mp fun ht => reg ⟨hf, ht⟩)
    have middle := strict_persistent_twoState_middle_singular I hw h00 hs o e hc persistent
    obtain ⟨_, fb, pad, _, _, _, _⟩ :=
      twoState_singular_binary_padding I hw h00 hs o e hc middle singular
    exact ⟨fb, pad⟩

/-- The rightmost digit clears a singleton on which it vanishes. A second
right digit pads the middle block, leaving one difference for that block
and one for the matching terminal singleton. -/
theorem middle_pair_two_right_pads_word_zero (I : MatrixInterp 4)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (a b : Sym) (ha : IsDigit a) (hb : IsDigit b)
    (firstZero : leading I b (first 0) (first 0) = 0)
    (comm : Commute (componentMinor I middle .f).mulVecLin (componentMinor I middle a).mulVecLin)
    (pad : ((componentMinor I middle .t).mulVecLin - (componentMinor I middle .f).mulVecLin) *
      (componentMinor I middle a).mulVecLin = 0)
    (x : V4) (w : List Bool) (count : 2 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin ((leading I b).mulVecLin x)) = 0 := by
  obtain ⟨u, v, rfl, hu, hv⟩ := split_difference_count w 1 1 count
  let D := fun a => (leading I a).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  have minor : componentMinor I first b = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact firstZero
  have z := three_component_product_zero I first middle last order
    [some ⟨b, hb⟩] (blockMask v ++ [some ⟨a, ha⟩]) (blockMask u)
    (fun y => by simp [threeBlockAction, minor])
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

/-- An unequal first singleton in a middle-pair layout is excluded by two
fixed right middle trits and the existing linear marked certificate. -/
theorem no_strict_of_middle_pair_unequal_first (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hFirst : leading I .t (first 0) (first 0) ≠ leading I .f (first 0) (first 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have hLast := strict_three_component_last_singleton_matching I hw h00 hs first middle last order
  have persistent := strict_middle_pair_persistent I hw h00 hs first last middle order o hc
  obtain ⟨comm, pad⟩ := strict_persistent_pair_middle_pad I hw h00 hs o middle hc persistent
  have firstZero := (sinkSingleton_unequal_ternary I (first 0)
    (three_component_first_singleton_sink I first middle last order) hw hFirst).1
  apply no_strict_of_sink_middle_padded_bit_model I hw h00 _ r hs
  apply pad_bit_model_of_right_context_where I 6 2 1 (List.map tritSym) (· == [1, 1])
  intro c _ allowed w count x
  have shape : c = [1, 1] := beq_iff_eq.mp allowed
  subst c
  rw [← difference_word_apply]
  have padded : linearWord I ([1, 1].map tritSym) = leading I .d1 * leading I .d1 := by
    simp [AstraC3.linearWord, leading_eval, tritSym]
  rw [padded, ← Matrix.mulVec_mulVec]
  exact middle_pair_two_right_pads_word_zero I first last middle order hLast .d1 .d1 trivial trivial
    firstZero comm pad.1 x w (by omega)

/-- The first singleton of a strict middle-pair layout must match too. -/
theorem strict_middle_pair_first_matching (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle) :
    leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0) := by
  by_contra hFirst
  exact no_strict_of_middle_pair_unequal_first I hw h00 first last middle order o hc hFirst r hs

/-- Every strict middle pair has both mixed vanishing thresholds
around one middle trit, with the original affine columns
and markers. Both singleton matching conditions are derived. -/
theorem strict_middle_pair_split_models (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (k j : ℕ) :
    PadModelFor I (k + j) 0 (fun _ => true) (splitPrefixTerms k j 2 1)
      (splitPrefixPadWord k (fun _ => [.d1]) (fun _ => [])) ∧
    PadModelFor I (k + j) 0 (fun _ => true) (splitPrefixTerms k j 1 2)
      (splitPrefixPadWord k (fun _ => [.d1]) (fun _ => [])) := by
  have hLast := strict_three_component_last_singleton_matching I hw h00 hs first middle last order
  have hFirst := strict_middle_pair_first_matching I hw h00 hs first last middle order o hc
  have persistent := strict_middle_pair_persistent I hw h00 hs first last middle order o hc
  obtain ⟨comm, pad⟩ := strict_persistent_pair_middle_pad I hw h00 hs o middle hc persistent
  constructor
  · apply pad_bit_model_of_split_prefix I k j 0 2 1 (fun _ => [.d1]) (fun _ => []) (fun _ => true)
    intro c _ _ x l q hl hq
    simpa [AstraC3.linearWord, leading_eval] using
      middle_pair_right_pad_split_zero I first last middle order hFirst hLast .d1 trivial
        comm pad.1 x l q hl hq
  · apply pad_bit_model_of_split_prefix I k j 0 1 2 (fun _ => [.d1]) (fun _ => []) (fun _ => true)
    intro c _ _ x l q hl hq
    simpa [AstraC3.linearWord, leading_eval] using
      middle_pair_left_pad_split_zero I first last middle order hFirst hLast .d1 trivial
        comm pad.2 x l q hl hq

end
end LogicUnity.Lanes.AstraC4
