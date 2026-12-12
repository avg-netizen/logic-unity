import LogicUnity.Lanes.AstraC4.TwoPlusTwoComponents
import LogicUnity.Lanes.AstraC4.TwoPlusTwoFinite
import LogicUnity.Lanes.AstraC4.TwoSidedTritCertificates
import LogicUnity.Lanes.AstraC4.ThreePlusOneResidual

/-! Exclusion of two persistent two-state leading components. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  Module Matrix DifferenceSpace

noncomputable section

private theorem padded_kernel_supported (I : MatrixInterp 4) (o : Fin 4)
    (x : V4) (hx : localDigit I o .f *ᵥ x = 0) (i : Fin 4) (hi : ¬ InClass I o i) :
    x i = 0 := by
  classical
  have row (j) : localDigit I o .f i j = (1 : Block) i j := by
    simp [localDigit, localBlock, hi]
  have h := congrFun hx i
  change ∑ j, localDigit I o .f i j * x j = 0 at h
  simp only [row] at h
  change ((1 : Block) *ᵥ x) i = 0 at h
  simpa only [Matrix.one_mulVec] using h

private theorem compressed_kernel_of_padded (I : MatrixInterp 4) (o : Fin 4)
    (x : V4) (hx : localDigit I o .f *ᵥ x = 0) : componentDigit I .f *ᵥ x = 0 := by
  classical
  rw [← hx]
  funext i
  change (∑ j, componentDigit I .f i j * x j) = ∑ j, localDigit I o .f i j * x j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : InClass I o j
  · by_cases hi : InClass I o i
    · have ret := returns_trans I hj.1 hi.2
      simp [componentDigit, componentPart, ret, localDigit, localBlock, hi, hj]
    · have ne : i ≠ j := fun eq => hi (eq ▸ hj)
      have zero : componentDigit I .f i j = 0 := by
        by_cases ret : returnsTo I j i
        · by_contra h
          have nz : leading I .f i j ≠ 0 := by simpa [componentDigit, componentPart, ret] using h
          exact hi ⟨returns_trans I (leading_supported I (a := .f) trivial _ _ nz) hj.1,
            returns_trans I hj.2 ret⟩
        · simp [componentDigit, componentPart, ret]
      simp [zero, localDigit, localBlock, hi, Matrix.one_apply_ne ne]
  · rw [padded_kernel_supported I o x hx j hj, mul_zero, mul_zero]

/-- Binary zero is singular on at most one leading component in a strict candidate. -/
theorem strict_distinct_components_f_regular_or (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (os ot : Fin 4) (distinct : ¬ InClass I os ot) :
    (localDigit I os .f).det ≠ 0 ∨ (localDigit I ot .f).det ≠ 0 := by
  by_contra! both
  obtain ⟨x, hx, xzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr both.1
  obtain ⟨y, hy, yzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr both.2
  let K := (componentDigit I .f).mulVecLin.ker
  let u : K := ⟨x, compressed_kernel_of_padded I os x xzero⟩
  let v : K := ⟨y, compressed_kernel_of_padded I ot y yzero⟩
  have disjoint (i : Fin 4) (a : InClass I os i) (b : InClass I ot i) : False :=
    distinct ⟨returns_trans I b.2 a.1, returns_trans I a.2 b.1⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  have yi : y i = 0 := padded_kernel_supported I ot y yzero i
    (fun h => disjoint i (not_not.mp fun h' => hi (padded_kernel_supported I os x xzero i h')) h)
  have xj : x j = 0 := padded_kernel_supported I os x xzero j
    (fun h => disjoint j h (not_not.mp fun h' => hj (padded_kernel_supported I ot y yzero j h')))
  have indep : LinearIndependent ℝ ![u, v] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    have left := congrArg (fun z : K => z.val i) h
    have right := congrArg (fun z : K => z.val j) h
    change a * x i + b * y i = 0 at left
    change a * x j + b * y j = 0 at right
    rw [yi, mul_zero, add_zero] at left
    rw [xj, mul_zero, zero_add] at right
    exact ⟨(mul_eq_zero.mp left).resolve_right hi, (mul_eq_zero.mp right).resolve_right hj⟩
  have nullity : 2 ≤ finrank ℝ K := by simpa using indep.fintype_card_le_finrank
  have rank := strict_compressed_f_rank I h00 hw hs
  have dims := (componentDigit I .f).mulVecLin.finrank_range_add_finrank_ker
  change (componentDigit I .f).rank + finrank ℝ K = finrank ℝ V4 at dims
  rw [Module.finrank_fin_fun] at dims
  omega

private theorem commuting_difference_factor {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F E : Module.End ℝ V) (h : Commute E F) (w : List Bool) (hw : 1 ≤ w.count true) :
    ∃ U : Module.End ℝ V, word F E w = E * U ∧ Commute E U := by
  have all (z : List Bool) : Commute E (word F E z) := by
    induction z with
    | nil => exact Commute.one_right E
    | cons b z ih =>
      cases b
      · exact h.mul_right ih
      · exact (Commute.refl E).mul_right ih
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · obtain ⟨U, heq, comm⟩ := ih (by simpa using hw)
      refine ⟨F * U, ?_, h.mul_right comm⟩
      change F * word F E w = E * (F * U)
      rw [heq, ← mul_assoc, h.symm.eq, mul_assoc]
    · exact ⟨word F E w, rfl, all w⟩

/-- A pad annihilating the difference on both sides annihilates every
positive-difference word when binary zero commutes with that difference. -/
theorem two_sided_word_of_singular_pad {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F E P : Module.End ℝ V) (comm : Commute E F) (pad : TwoSidedPad E P)
    (w : List Bool) (hw : 1 ≤ w.count true) (x : V) :
    word F E w (P x) = 0 ∧ P (word F E w x) = 0 := by
  obtain ⟨U, eq, hc⟩ := commuting_difference_factor F E comm w hw
  have left : (word F E w) * P = 0 := by
    rw [eq, hc.eq, mul_assoc, pad.1, mul_zero]
  have right : P * word F E w = 0 := by
    rw [eq, ← mul_assoc, pad.2, zero_mul]
  exact ⟨LinearMap.congr_fun left x, LinearMap.congr_fun right x⟩

/-- For a persistent two-state component, choose trits zero and one when
binary zero is singular, and trits one and two when it is regular. Each
chosen trit kills every positive difference word on both sides. -/
theorem persistent_two_state_trit_words_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (a : Fin 3) (admitted : if (localDigit I o .f).det = 0 then lowerTrit a = true else upperTrit a = true)
    (x : Fin 2 → ℝ) (w : List Bool) (hwc : 1 ≤ w.count true) :
    let D := fun b => (componentMinor I e b).mulVecLin
    let E := D .t - D .f
    word (D .f) E w (D (tritSym a) x) = 0 ∧ D (tritSym a) (word (D .f) E w x) = 0 := by
  have singular (h : (localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0) := by
    have middle := strict_persistent_twoState_middle_singular I hw h00 hs o e hc persistent
    exact twoState_singular_binary_padding I hw h00 hs o e hc middle h
  by_cases hf : (localDigit I o .f).det = 0
  · obtain ⟨comm, _, one, zero, _, _, _⟩ := singular (Or.inl hf)
    apply two_sided_word_of_singular_pad _ _ _ (comm.symm.sub_left (Commute.refl _)) _ w hwc x
    fin_cases a
    · exact zero hf
    · exact one
    · simp [hf, lowerTrit] at admitted
  · by_cases ht : (localDigit I o .t).det = 0
    · obtain ⟨comm, _, one, _, two, _, _⟩ := singular (Or.inr ht)
      apply two_sided_word_of_singular_pad _ _ _ (comm.symm.sub_left (Commute.refl _)) _ w hwc x
      fin_cases a
      · simp [hf, upperTrit] at admitted
      · exact one
      · exact two ht
    · obtain ⟨comm, left, right⟩ :=
        persistent_two_state_ternary_annihilation I hw h00 hs o e hc hf ht persistent a
      exact ⟨word_right_pad_zero _ _ _ comm left w hwc x,
        word_left_pad_zero _ _ _ comm right w hwc x⟩

private theorem no_strict_of_ordered_persistent_two_plus_two (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (os ot : Fin 4) (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (distinct : ¬ InClass I os ot)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink)
    (persistence : ∀ o ∈ ({os, ot} : Set (Fin 4)), ∀ k : ℕ, ∃ w : List Bool,
      k ≤ w.count true ∧ bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) : False := by
  let choose (o : Fin 4) (a : Fin 3) := if (localDigit I o .f).det = 0 then lowerTrit a else upperTrit a
  have bound (k : ℕ) : PadModelFor I k 2 (fun e => twoSidedTritAllowed (choose ot) (choose os) e.trits)
      (bitPadTerms k 1) twoSidedTritPadWord := by
    apply pad_bit_model_of_two_sided_trits_where
    intro a b allowed x w count
    have allowPair : choose ot a = true ∧ choose os b = true := by
      simpa only [twoSidedTritAllowed, Bool.and_eq_true] using allowed
    have padS := persistent_two_state_trit_words_zero I hw h00 hs os source hcs (persistence os (by simp))
      b (by simpa [choose, apply_ite] using allowPair.2)
    have padT := persistent_two_state_trit_words_zero I hw h00 hs ot sink hct (persistence ot (by simp))
      a (by simpa [choose, apply_ite] using allowPair.1)
    exact two_component_word_zero_between_digits I source sink order _ _
      (by fin_cases a <;> trivial) (by fin_cases b <;> trivial) 1 1
      (fun v u hu => (padS v u hu).1) (fun v u hu => (padT v u hu).2) x w (by omega)
  have regular := strict_distinct_components_f_regular_or I hw h00 hs os ot distinct
  by_cases hF : (localDigit I os .f).det = 0
  · have t := regular.resolve_left (not_not_intro hF)
    exact no_strict_of_upper_lower_trit_bit_model I hw h00
      (by unfold TwoSidedUpperLowerTritRoutes.allow; simpa [choose, hF, t] using bound 5) r hs
  · by_cases hT : (localDigit I ot .f).det = 0
    · exact no_strict_of_lower_upper_trit_bit_model I hw h00
        (by unfold TwoSidedLowerUpperTritRoutes.allow; simpa [choose, hF, hT] using bound 3) r hs
    · exact no_strict_of_upper_upper_trit_bit_model I hw h00
        (by unfold TwoSidedUpperUpperTritRoutes.allow; simpa [choose, hF, hT] using bound 4) r hs

/-- Two distinct persistent two-state components cannot occur in a strict
real dimension-four interpretation, with any binary-rank combination. -/
theorem no_strict_of_two_persistent_two_state_components (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (os ot : Fin 4) (source sink : Fin 2 ↪ Fin 4) (distinct : ¬ InClass I os ot)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink)
    (persistence : ∀ o ∈ ({os, ot} : Set (Fin 4)), ∀ k : ℕ, ∃ w : List Bool,
      k ≤ w.count true ∧ bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    False := by
  rcases two_component_order_or_swap I os ot source sink distinct hcs hct with order | order
  · exact no_strict_of_ordered_persistent_two_plus_two I hw h00 hs os ot source sink
      order distinct hcs hct persistence
  · exact no_strict_of_ordered_persistent_two_plus_two I hw h00 hs ot os sink source
      order (fun h => distinct ⟨h.2, h.1⟩) hct hcs
      (by simpa [Set.pair_comm] using persistence)

private theorem enumerate_two_state_component (I : MatrixInterp 4) (o : Fin 4)
    (size : (leadingComponent I o).card = 2) :
    ∃ e : Fin 2 ↪ Fin 4, ∀ i, InClass I o i ↔ i ∈ Set.range e := by
  let q := (Finset.equivFinOfCardEq size).symm
  let e : Fin 2 ↪ Fin 4 := ⟨fun i => (q i).val, Subtype.val_injective.comp q.injective⟩
  refine ⟨e, fun i => ?_⟩
  have mem : i ∈ leadingComponent I o ↔ InClass I o i := by
    classical
    simp [leadingComponent]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := q.surjective ⟨i, mem.mpr h⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j, rfl⟩
    exact mem.mp (q j).prop

/-- Real dimension-four strictness excludes the entire `2+2` partition. -/
theorem no_strict_of_two_plus_two (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (os ot : Fin 4) (distinct : ¬ InClass I os ot)
    (sizeS : (leadingComponent I os).card = 2) (sizeT : (leadingComponent I ot).card = 2) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨source, hcs⟩ := enumerate_two_state_component I os sizeS
  obtain ⟨sink, hct⟩ := enumerate_two_state_component I ot sizeT
  have both := two_component_order_or_swap I os ot source sink distinct hcs hct
  have persistent := both.elim
    (fun order => strict_two_plus_two_components_persistent I hw h00 hs source sink order os ot hcs hct)
    (fun order => (strict_two_plus_two_components_persistent I hw h00 hs sink source order ot os hct hcs).symm)
  apply no_strict_of_two_persistent_two_state_components I hw h00 hs os ot source sink distinct hcs hct
  intro o ho
  rcases Set.mem_insert_iff.mp ho with rfl | ho
  · exact persistent.1
  · obtain rfl := Set.mem_singleton_iff.mp ho
    exact persistent.2

end
end LogicUnity.Lanes.AstraC4
