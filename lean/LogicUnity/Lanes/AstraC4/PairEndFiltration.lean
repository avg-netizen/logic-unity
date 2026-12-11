import LogicUnity.Lanes.AstraC4.PairFiltration

/-! Endpoint two-state blocks: exclude two unequal predecessors, or an unequal
first singleton followed by a matching singleton. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  Matrix DifferenceSpace

noncomputable section

/-- Adjacent first and middle blocks can exchange places when the reverse
cross entries vanish too. -/
def ThreeComponentOrder.swap_first_middle (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (reverseZero : ∀ a, IsDigit a → ∀ i j, leading I a (middle i) (first j) = 0) :
    ThreeComponentOrder I middle first last := by
  let swapLevel : Fin 3 → Fin 3 := ![1, 0, 2]
  refine ⟨fun i => swapLevel (order.level i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((by decide : ∀ k : Fin 3, swapLevel k = 0 ↔ k = 1) (order.level i)).trans (order.middle_iff i)
  · intro i
    exact ((by decide : ∀ k : Fin 3, swapLevel k = 1 ↔ k = 0) (order.level i)).trans (order.first_iff i)
  · intro i
    exact ((by decide : ∀ k : Fin 3, swapLevel k = 2 ↔ k = 2) (order.level i)).trans (order.last_iff i)
  · intro a ha i j hij
    by_cases old : order.level i < order.level j
    · exact order.zero a ha i j old
    · have reverse : order.level i = 1 ∧ order.level j = 0 :=
        (by decide : ∀ u v : Fin 3, ¬ u < v → swapLevel u < swapLevel v → u = 1 ∧ v = 0)
          (order.level i) (order.level j) old hij
      obtain ⟨u, rfl⟩ := (order.middle_iff i).mp reverse.1
      obtain ⟨v, rfl⟩ := (order.first_iff j).mp reverse.2
      exact reverseZero a ha u v

/-- Adjacent middle and last blocks can exchange places when the reverse
cross entries vanish too. -/
def ThreeComponentOrder.swap_middle_last (I : MatrixInterp 4) {n m l : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin m ↪ Fin 4) (last : Fin l ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (reverseZero : ∀ a, IsDigit a → ∀ i j, leading I a (last i) (middle j) = 0) :
    ThreeComponentOrder I first last middle := by
  let swapLevel : Fin 3 → Fin 3 := ![0, 2, 1]
  refine ⟨fun i => swapLevel (order.level i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((by decide : ∀ k : Fin 3, swapLevel k = 0 ↔ k = 0) (order.level i)).trans (order.first_iff i)
  · intro i
    exact ((by decide : ∀ k : Fin 3, swapLevel k = 1 ↔ k = 2) (order.level i)).trans (order.last_iff i)
  · intro i
    exact ((by decide : ∀ k : Fin 3, swapLevel k = 2 ↔ k = 1) (order.level i)).trans (order.middle_iff i)
  · intro a ha i j hij
    by_cases old : order.level i < order.level j
    · exact order.zero a ha i j old
    · have reverse : order.level i = 2 ∧ order.level j = 1 :=
        (by decide : ∀ u v : Fin 3, ¬ u < v → swapLevel u < swapLevel v → u = 2 ∧ v = 1)
          (order.level i) (order.level j) old hij
      obtain ⟨u, rfl⟩ := (order.last_iff i).mp reverse.1
      obtain ⟨v, rfl⟩ := (order.middle_iff j).mp reverse.2
      exact reverseZero a ha u v

private theorem middle_singleton_diag_product (I : MatrixInterp 4) {n m : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin 1 ↪ Fin 4) (last : Fin m ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (a b : Sym) (ha : IsDigit a) (hb : IsDigit b) :
    (leading I a * leading I b) (middle 0) (middle 0) =
      leading I a (middle 0) (middle 0) * leading I b (middle 0) (middle 0) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (middle 0)]
  · intro j _ hj
    have hmid : order.level (middle 0) = 1 := (order.middle_iff _).mpr ⟨0, rfl⟩
    have ne : order.level j ≠ 1 := by
      intro heq
      obtain ⟨i, rfl⟩ := (order.middle_iff j).mp heq
      fin_cases i
      exact hj rfl
    rcases lt_or_gt_of_ne ne with lo | hi
    · rw [order.zero b hb j (middle 0) (by omega), mul_zero]
    · rw [order.zero a ha (middle 0) j (by omega), zero_mul]
  · simp

/-- The scalar radix obstruction holds on the intervening singleton even
when that singleton has incident entries on both sides. -/
theorem three_component_middle_unequal_zero (I : MatrixInterp 4) {n m : ℕ}
    (hw : I.WeaklyOrients)
    (first : Fin n ↪ Fin 4) (middle : Fin 1 ↪ Fin 4) (last : Fin m ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (unequal : leading I .t (middle 0) (middle 0) ≠ leading I .f (middle 0) (middle 0)) :
    leading I .d1 (middle 0) (middle 0) = 0 := by
  let d := fun a => leading I a (middle 0) (middle 0)
  have equality {a b c e : Sym} (ha : IsDigit a) (hb : IsDigit b)
      (hc : IsDigit c) (he : IsDigit e) {r : Rule} (hr : DigitRule r)
      (lhs : r.lhs = [a,b]) (rhs : r.rhs = [c,e]) : d a * d b = d c * d e := by
    have p := digit_eq_diagonal I hw hr (middle 0).castSucc
    rw [lhs, rhs] at p
    have side (u v : Sym) :
        (leading I u * leading I v) (middle 0) (middle 0) =
          I.eval [u,v] (middle 0).castSucc (middle 0).castSucc := by
      have h := congrFun (congrFun (leading_eval I [u,v]) (middle 0)) (middle 0)
      simpa [Matrix.submatrix_apply] using h.symm
    change leading I a (middle 0) (middle 0) * leading I b (middle 0) (middle 0) =
      leading I c (middle 0) (middle 0) * leading I e (middle 0) (middle 0)
    rw [← middle_singleton_diag_product I first middle last order a b ha hb,
      ← middle_singleton_diag_product I first middle last order c e hc he, side, side]
    exact p
  have fab : d .f * d .d1 = d .d0 * d .t :=
    equality trivial trivial trivial trivial (r := .f1) trivial rfl rfl
  have tab : d .t * d .d0 = d .d1 * d .t :=
    equality trivial trivial trivial trivial (r := .t0) trivial rfl rfl
  by_cases tz : d .t = 0
  · have fn : d .f ≠ 0 := by simpa [d, tz] using Ne.symm unequal
    rw [tz, mul_zero] at fab
    exact (mul_eq_zero.mp fab).resolve_left fn
  · have ab : d .d0 = d .d1 := mul_right_cancel₀ tz (by simpa [mul_comm] using tab)
    rw [ab, mul_comm (d .d1) (d .t), ← sub_eq_zero, ← sub_mul] at fab
    exact (mul_eq_zero.mp fab).resolve_left (sub_ne_zero.mpr unequal.symm)

private theorem first_two_zero_middle_trits (I : MatrixInterp 4)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (hFirst : leading I .d1 (first 0) (first 0) = 0)
    (hMiddle : leading I .d1 (middle 0) (middle 0) = 0)
    (left : List ThreeBlockFactor)
    (lastZero : ∀ y, threeBlockAction (fun a => (componentMinor I last a).mulVecLin) left y = 0)
    (x : V4) :
    threeBlockAction (fun a => (leading I a).mulVecLin)
      (left ++ [some ⟨.d1, trivial⟩] ++ [some ⟨.d1, trivial⟩]) x = 0 := by
  have fzero : componentMinor I first .d1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact hFirst
  have mzero : componentMinor I middle .d1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact hMiddle
  exact three_component_product_zero I first middle last order
    [some ⟨.d1, trivial⟩] [some ⟨.d1, trivial⟩] left
    (fun y => by simp [threeBlockAction, fzero])
    (fun y => by simp [threeBlockAction, mzero]) lastZero x

/-- Both preceding singletons cannot have unequal binary diagonals when
the two-state component is at the left end of the marked matrix product. -/
theorem no_strict_of_leftmost_pair_both_singletons_unequal (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last)
    (hFirst : leading I .t (first 0) (first 0) ≠ leading I .f (first 0) (first 0))
    (hMiddle : leading I .t (middle 0) (middle 0) ≠ leading I .f (middle 0) (middle 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have fzero := (sinkSingleton_unequal_ternary I (first 0)
    (three_component_first_singleton_sink I first middle last order) hw hFirst).1
  have mzero := three_component_middle_unequal_zero I hw first middle last order hMiddle
  let D := fun a => (leading I a).mulVecLin
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  by_cases p : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0
  · obtain ⟨comm, pad⟩ := strict_persistent_pair_middle_pad I hw h00 hs o last hc p
    apply no_strict_of_right111_word_zero I hw h00 _ r hs
    intro x w count
    have z := first_two_zero_middle_trits I first middle last order fzero mzero
      (blockMask w ++ [some ⟨.d1, trivial⟩])
      (fun y => by
        simp only [block_action_append, blockMask_action, Module.End.mul_apply]
        simpa only [threeBlockAction, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some, Module.End.mul_apply]
          using word_right_pad_zero _ _ _ comm.eq pad.1 w count y) x
    simp only [block_action_append, blockMask_action, Module.End.mul_apply] at z
    rw [eqE]
    simpa only [threeBlockAction, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some, Module.End.mul_apply] using z
  · have zero (x : V4) (w : List Bool) (count : 2 ≤ w.count true) :
        word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
          ((leading I .d1).mulVecLin ((leading I .d1).mulVecLin x)) = 0 := by
      have z := first_two_zero_middle_trits I first middle last order fzero mzero (blockMask w)
        (fun y => by simpa only [blockMask_action, LinearMap.zero_apply] using
          LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o last hc p w count) y) x
      simp only [block_action_append, blockMask_action, Module.End.mul_apply] at z
      rw [eqE]
      simpa only [threeBlockAction, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some, Module.End.mul_apply] using z
    apply no_strict_of_sink_middle_padded_bit_model I hw h00 _ r hs
    apply pad_bit_model_of_right_context_where I 6 2 1 (List.map tritSym) (· == [1, 1])
    intro c _ allowed w count x
    have shape : c = [1, 1] := beq_iff_eq.mp allowed
    subst c
    rw [← difference_word_apply]
    have padded : linearWord I ([1, 1].map tritSym) = leading I .d1 * leading I .d1 := by
      simp [AstraC3.linearWord, leading_eval, tritSym]
    rw [padded, ← Matrix.mulVec_mulVec]
    exact zero x w (by omega)

private theorem pair_f_regular_of_zero_first (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last)
    (hf : leading I .f (first 0) (first 0) = 0) : (localDigit I o .f).det ≠ 0 := by
  have sink := three_component_first_singleton_sink I first middle last order
  have singular : (localDigit I (first 0) .f).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (first 0)
    intro j
    by_cases hj : j = first 0
    · subst j
      simp [localDigit, localBlock, InClass, returns_refl, hf]
    · simp [localDigit, localBlock, sink .f trivial j hj, Matrix.one_apply_ne (Ne.symm hj)]
  have distinct : ¬ InClass I (first 0) o := by
    intro same
    obtain ⟨j, eq⟩ := (hc (first 0)).mp ⟨same.2, same.1⟩
    have hfirst : order.level (first 0) = 0 := (order.first_iff _).mpr ⟨0, rfl⟩
    have hlast : order.level (last j) = 2 := (order.last_iff _).mpr ⟨j, rfl⟩
    rw [eq] at hlast
    omega
  exact (strict_distinct_components_f_regular_or I hw h00 hs (first 0) o distinct).resolve_left
    (not_not_intro singular)

private theorem no_strict_of_leftmost_finite_pair_unequal_first_matching_middle (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last)
    (hFirst : leading I .t (first 0) (first 0) ≠ leading I .f (first 0) (first 0))
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0))
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have bound (a : Sym) (ha : IsDigit a) (zero : leading I a (first 0) (first 0) = 0)
      (x : V4) (w : List Bool) (count : 2 < w.count true) :
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
        ((leading I a).mulVecLin x) = 0 :=
    three_component_zero_first_pad_word_zero I first middle last order a ha zero 1 2
      (matching_singleton_word_zero I middle hMiddle)
      (fun v u hu => LinearMap.congr_fun
        (two_state_minor_word_zero_of_nonpersistent I o last hc finite u hu) v) x w (by omega)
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

/-- A leftmost pair is excluded when the first singleton is unequal and
the intervening singleton matches. Endpoint trit pairs handle persistence;
one-sided quadratic certificates handle nonpersistence. -/
theorem no_strict_of_leftmost_pair_unequal_first_matching_middle (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last)
    (hFirst : leading I .t (first 0) (first 0) ≠ leading I .f (first 0) (first 0))
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases p : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0
  swap
  · exact no_strict_of_leftmost_finite_pair_unequal_first_matching_middle I hw h00
      first middle last order o hc hFirst hMiddle p r hs
  let left := fun a => if (localDigit I o .f).det = 0 then lowerTrit a else upperTrit a
  let right := fun a => if leading I .f (first 0) (first 0) = 0 then lowerTrit a else upperTrit a
  obtain ⟨hb, htwo, hzero⟩ := sinkSingleton_unequal_ternary I (first 0)
    (three_component_first_singleton_sink I first middle last order) hw hFirst
  have scalarZero (b : Fin 3) (allowed : right b = true) :
      leading I (tritSym b) (first 0) (first 0) = 0 := by
    by_cases hf : leading I .f (first 0) (first 0) = 0
    · have ht : leading I .t (first 0) (first 0) ≠ 0 := by simpa [hf] using hFirst
      fin_cases b
      · exact hzero ht
      · exact hb
      · simp [right, hf, lowerTrit] at allowed
    · fin_cases b
      · simp [right, hf, upperTrit] at allowed
      · exact hb
      · exact htwo hf
  have bound (k : ℕ) : PadModelFor I k 2
      (fun e => twoSidedTritAllowed left right e.trits) (bitPadTerms k 1) twoSidedTritPadWord := by
    apply pad_bit_model_of_two_sided_trits_where
    intro a b allowed x w count
    have permitted : left a = true ∧ right b = true := by
      simpa only [twoSidedTritAllowed, Bool.and_eq_true] using allowed
    have firstZero : componentMinor I first (tritSym b) = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact scalarZero b permitted.2
    have localLast := persistent_two_state_trit_words_zero I hw h00 hs o last hc p a
      (by simpa [left, apply_ite] using permitted.1)
    have z := three_component_padded_word_zero I first middle last order
      [some ⟨tritSym a, by fin_cases a <;> trivial⟩]
      [some ⟨tritSym b, by fin_cases b <;> trivial⟩] 0 1 1
      (fun v u _ => by
        simp only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, Option.elim_some, firstZero, Matrix.mulVecLin_zero, LinearMap.zero_apply, map_zero])
      (matching_singleton_word_zero I middle hMiddle)
      (fun v u hu => by
        simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, Option.elim_some] using (localLast v u hu).2)
      x w (by omega)
    simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Option.elim_some] using z
  by_cases hf : leading I .f (first 0) (first 0) = 0
  · have regular := pair_f_regular_of_zero_first I hw h00 hs first middle last order o hc hf
    exact no_strict_of_upper_lower_trit_bit_model I hw h00
      (by unfold TwoSidedUpperLowerTritRoutes.allow; simpa [left, right, hf, regular] using bound 5) r hs
  · by_cases hp : (localDigit I o .f).det = 0
    · exact no_strict_of_lower_upper_trit_bit_model I hw h00
        (by unfold TwoSidedLowerUpperTritRoutes.allow; simpa [left, right, hf, hp] using bound 3) r hs
    · exact no_strict_of_upper_upper_trit_bit_model I hw h00
        (by unfold TwoSidedUpperUpperTritRoutes.allow; simpa [left, right, hf, hp] using bound 4) r hs

/-- At a strict leftmost pair, the first singleton must match and the
intervening singleton must be unequal. All other singleton patterns are excluded. -/
theorem strict_leftmost_pair_singleton_pattern (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last) :
    leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0) ∧
      leading I .t (middle 0) (middle 0) ≠ leading I .f (middle 0) (middle 0) := by
  by_cases hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0)
  · refine ⟨hFirst, ?_⟩
    intro hMiddle
    exact no_strict_of_leftmost_pair_matching_singletons I hw h00 first middle last order o hc
      hFirst hMiddle r hs
  · by_cases hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0)
    · exact (no_strict_of_leftmost_pair_unequal_first_matching_middle I hw h00 first middle last
        order o hc hFirst hMiddle r hs).elim
    · exact (no_strict_of_leftmost_pair_both_singletons_unequal I hw h00 first middle last
        order o hc hFirst hMiddle r hs).elim

/-- A strict rightmost pair must receive a genuine digit-support link from
the intervening unequal singleton. Together with its singleton link, all
three blocks therefore form a chain. -/
theorem strict_rightmost_pair_pair_link (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range first) :
    ∃ a, IsDigit a ∧ ∃ j, 0 < leading I a (middle 0) (first j) := by
  by_contra! missing
  have zero (a : Sym) (ha : IsDigit a) (i : Fin 1) (j : Fin 2) :
      leading I a (middle i) (first j) = 0 := by
    fin_cases i
    exact le_antisymm (missing a ha j) (I.nonneg a (middle 0).castSucc (first j).castSucc)
  have swapped := ThreeComponentOrder.swap_first_middle I first middle last order zero
  exact no_strict_of_middle_pair_unequal_first I hw h00 middle last first swapped o hc
    (strict_rightmost_pair_middle_unequal I hw h00 hs first middle last order o hc) r hs

/-- A strict middle pair must have nonzero digit entries on both adjacent
block boundaries. Otherwise an admissible swap gives an excluded end pair. -/
theorem strict_middle_pair_adjacent_links (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle) :
    (∃ a, IsDigit a ∧ ∃ i, 0 < leading I a (middle i) (first 0)) ∧
      (∃ a, IsDigit a ∧ ∃ j, 0 < leading I a (last 0) (middle j)) := by
  have hFirst := strict_middle_pair_first_matching I hw h00 hs first last middle order o hc
  have hLast := strict_three_component_last_singleton_matching I hw h00 hs first middle last order
  constructor
  · by_contra! missing
    have zero (a : Sym) (ha : IsDigit a) (i : Fin 2) (j : Fin 1) :
        leading I a (middle i) (first j) = 0 := by
      fin_cases j
      exact le_antisymm (missing a ha i) (I.nonneg a (middle i).castSucc (first 0).castSucc)
    exact no_strict_of_rightmost_pair_matching_singletons I hw h00 middle first last
      (ThreeComponentOrder.swap_first_middle I first middle last order zero) o hc hFirst hLast r hs
  · by_contra! missing
    have zero (a : Sym) (ha : IsDigit a) (i : Fin 1) (j : Fin 2) :
        leading I a (last i) (middle j) = 0 := by
      fin_cases i
      exact le_antisymm (missing a ha j) (I.nonneg a (last 0).castSucc (middle j).castSucc)
    exact no_strict_of_leftmost_pair_matching_singletons I hw h00 first last middle
      (ThreeComponentOrder.swap_middle_last I first middle last order zero) o hc hFirst hLast r hs

/-- The surviving leftmost-pair pattern also requires positive entries on
both adjacent boundaries; neither singleton can be bypassed by reordering. -/
theorem strict_leftmost_pair_adjacent_links (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last) :
    (∃ a, IsDigit a ∧ 0 < leading I a (middle 0) (first 0)) ∧
      (∃ a, IsDigit a ∧ ∃ i, 0 < leading I a (last i) (middle 0)) := by
  obtain ⟨hFirst, hMiddle⟩ := strict_leftmost_pair_singleton_pattern I hw h00 hs first middle last order o hc
  constructor
  · by_contra! missing
    have zero (a : Sym) (ha : IsDigit a) (i j : Fin 1) :
        leading I a (middle i) (first j) = 0 := by
      fin_cases i
      fin_cases j
      exact le_antisymm (missing a ha) (I.nonneg a (middle 0).castSucc (first 0).castSucc)
    exact no_strict_of_leftmost_pair_unequal_first_matching_middle I hw h00 middle first last
      (ThreeComponentOrder.swap_first_middle I first middle last order zero) o hc hMiddle hFirst r hs
  · by_contra! missing
    have zero (a : Sym) (ha : IsDigit a) (i : Fin 2) (j : Fin 1) :
        leading I a (last i) (middle j) = 0 := by
      fin_cases j
      exact le_antisymm (missing a ha i) (I.nonneg a (last i).castSucc (middle 0).castSucc)
    have hMatching := strict_three_component_last_singleton_matching I hw h00 hs first last middle
      (ThreeComponentOrder.swap_middle_last I first middle last order zero)
    exact hMiddle hMatching

end
end LogicUnity.Lanes.AstraC4
