import LogicUnity.Lanes.AstraC4.SourceSingleton
import LogicUnity.Lanes.AstraC4.TwoPlusTwoExclusion
import LogicUnity.Lanes.AstraC4.RightTripleMiddleCertificate
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-! Binary differences descend through consecutive equal-diagonal singleton states. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

/-- The digit blocks are upper triangular in the chosen leading coordinate order. -/
def DigitUpperIn (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4) : Prop :=
  ∀ a, IsDigit a → ∀ i j, j < i → leading I a (e i) (e j) = 0

/-- The column has zero entries beyond the first `k` states of the chosen order. -/
def SupportedBefore (e : Fin 4 ≃ Fin 4) (k : ℕ) (x : V4) : Prop :=
  ∀ i : Fin 4, k ≤ i.val → x (e i) = 0

namespace SupportedBefore

theorem mono {e : Fin 4 ≃ Fin 4} {k l : ℕ} {x : V4} (hx : SupportedBefore e k x) (h : k ≤ l) :
    SupportedBefore e l x := fun i hi => hx i (h.trans hi)

theorem all (e : Fin 4 ≃ Fin 4) (x : V4) : SupportedBefore e 4 x :=
  fun i hi => False.elim (i.isLt.not_ge hi)

theorem eq_zero {e : Fin 4 ≃ Fin 4} {x : V4} (hx : SupportedBefore e 0 x) : x = 0 := by
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  exact hx j (Nat.zero_le _)

theorem mulVec {e : Fin 4 ≃ Fin 4} {M : Block}
    (upper : ∀ i j, j < i → M (e i) (e j) = 0)
    {k : ℕ} {x : V4} (hx : SupportedBefore e k x) : SupportedBefore e k (M *ᵥ x) := by
  intro i hi
  change ∑ j, M (e i) j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨j, rfl⟩ := e.surjective j
  by_cases h : k ≤ j.val
  · rw [hx j h, mul_zero]
  · have lt : j < i := show j.val < i.val by omega
    rw [upper i j lt, zero_mul]

theorem mulVec_drop {e : Fin 4 ≃ Fin 4} {M : Block}
    (upper : ∀ i j, j < i → M (e i) (e j) = 0)
    {k : ℕ} (diag : ∀ i : Fin 4, i.val = k → M (e i) (e i) = 0)
    {x : V4} (hx : SupportedBefore e (k + 1) x) : SupportedBefore e k (M *ᵥ x) := by
  intro i hi
  by_cases lt : k < i.val
  · exact hx.mulVec upper i lt
  have ki : i.val = k := by omega
  change ∑ j, M (e i) j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases lt_trichotomy j i with lt | rfl | gt
  · rw [upper _ _ lt, zero_mul]
  · rw [diag _ ki, zero_mul]
  · have gt' : i.val < j.val := gt
    rw [hx j (by omega), mul_zero]

end SupportedBefore

/-- Each difference drops a state while traversing an interval of
matching binary diagonals. Ordinary binary-zero letters preserve the cutoff. -/
theorem difference_word_supported_before {e : Fin 4 ≃ Fin 4} {F E : Block}
    (upperF : ∀ i j, j < i → F (e i) (e j) = 0)
    (upperE : ∀ i j, j < i → E (e i) (e j) = 0)
    (w : List Bool) {lo n : ℕ} {x : V4} (hx : SupportedBefore e (lo + n) x)
    (diag : ∀ i : Fin 4, lo ≤ i.val → i.val < lo + n → E (e i) (e i) = 0)
    (enough : n ≤ w.count true) :
    SupportedBefore e lo (word F.mulVecLin E.mulVecLin w x) := by
  induction w generalizing lo n with
  | nil =>
    have hn : n = 0 := by simpa using enough
    simpa [hn] using hx
  | cons b w ih =>
    cases b
    · change SupportedBefore e lo (F *ᵥ word F.mulVecLin E.mulVecLin w x)
      exact (ih hx diag (by simpa using enough)).mulVec upperF
    · change SupportedBefore e lo (E *ᵥ word F.mulVecLin E.mulVecLin w x)
      cases n with
      | zero =>
        exact (ih hx diag (Nat.zero_le _)).mulVec upperE
      | succ n =>
        apply SupportedBefore.mulVec_drop upperE (fun i hi => diag i (by omega) (by omega))
        apply ih (n := n)
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx
        · intro i hi hn
          exact diag i (by omega) (by omega)
        · simpa using enough

private abbrev F (I : MatrixInterp 4) := leading I .f
private abbrev E (I : MatrixInterp 4) := leading I .t - leading I .f
private abbrev B (I : MatrixInterp 4) := leading I .d1

private theorem diffUpper {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4} (ht : DigitUpperIn I e) :
    ∀ i j, j < i → E I (e i) (e j) = 0 := by
  intro i j h
  simp [E, ht .f trivial i j h, ht .t trivial i j h]

/-- Matching binary diagonals in an ordered interval give one step of
descent per binary difference. -/
theorem ordered_digit_word_enters {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (w : List Bool) {lo n : ℕ} {x : V4}
    (hx : SupportedBefore e (lo + n) x)
    (diag : ∀ i : Fin 4, lo ≤ i.val → i.val < lo + n →
      leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (enough : n ≤ w.count true) :
    SupportedBefore e lo (word (F I).mulVecLin (E I).mulVecLin w x) :=
  difference_word_supported_before (ht .f trivial) (diffUpper ht) w hx
    (fun i hi hn => sub_eq_zero.mpr (diag i hi hn)) enough

private theorem diag_product {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) (i : Fin 4) :
    (leading I a * leading I b) (e i) (e i) =
      leading I a (e i) (e i) * leading I b (e i) (e i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases lt_trichotomy j i with h | rfl | h
    · rw [ht a ha _ _ h, zero_mul]
    · exact (hj rfl).elim
    · rw [ht b hb _ _ h, mul_zero]
  · simp

private theorem diag_digit_equality {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (i : Fin 4)
    {a b c d : Sym} (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d)
    {r : Rule} (dr : DigitRule r) (lhs : r.lhs = [a,b]) (rhs : r.rhs = [c,d]) :
    leading I a (e i) (e i) * leading I b (e i) (e i) =
      leading I c (e i) (e i) * leading I d (e i) (e i) := by
  have p := digit_eq_diagonal I hw dr (e i).castSucc
  rw [lhs, rhs] at p
  have side (u v : Sym) :
      (leading I u * leading I v) (e i) (e i) = I.eval [u,v] (e i).castSucc (e i).castSucc := by
    have h := congrFun (congrFun (leading_eval I [u,v]) (e i)) (e i)
    simpa [Matrix.submatrix_apply] using h.symm
  rw [← diag_product ht ha hb, ← diag_product ht hc hd, side, side]
  exact p

/-- Unequal binary diagonals force middle trit zero. If both binary
diagonals are nonzero, all three trits have zero diagonal. -/
theorem ordered_unequal_diagonal_trits {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (i : Fin 4)
    (unequal : leading I .t (e i) (e i) ≠ leading I .f (e i) (e i)) :
    B I (e i) (e i) = 0 ∧
      (leading I .f (e i) (e i) ≠ 0 → leading I .t (e i) (e i) ≠ 0 →
        ∀ c : Fin 3, leading I (tritSym c) (e i) (e i) = 0) := by
  let d := fun a => leading I a (e i) (e i)
  have fab : d .f * d .d1 = d .d0 * d .t :=
    diag_digit_equality ht hw i trivial trivial trivial trivial (r := .f1) trivial rfl rfl
  have tab : d .t * d .d0 = d .d1 * d .t :=
    diag_digit_equality ht hw i trivial trivial trivial trivial (r := .t0) trivial rfl rfl
  have fcb : d .f * d .d2 = d .d1 * d .f :=
    diag_digit_equality ht hw i trivial trivial trivial trivial (r := .f2) trivial rfl rfl
  have bz : d .d1 = 0 := by
    by_cases tz : d .t = 0
    · have fn : d .f ≠ 0 := by simpa [d, tz] using Ne.symm unequal
      rw [tz, mul_zero] at fab
      exact (mul_eq_zero.mp fab).resolve_left fn
    · have ab : d .d0 = d .d1 := mul_right_cancel₀ tz (by simpa [mul_comm] using tab)
      rw [ab, mul_comm (d .d1) (d .t), ← sub_eq_zero, ← sub_mul] at fab
      exact (mul_eq_zero.mp fab).resolve_left (sub_ne_zero.mpr unequal.symm)
  refine ⟨bz, fun fn tn c => ?_⟩
  rw [bz, mul_zero] at fab
  rw [bz, zero_mul] at fcb
  fin_cases c
  · exact (mul_eq_zero.mp fab.symm).resolve_right tn
  · exact bz
  · exact (mul_eq_zero.mp fcb).resolve_left fn

private theorem extend_coordinate_order (R : Fin 4 → Fin 4 → Prop)
    (hrefl : ∀ i, R i i) (htrans : ∀ i j k, R i j → R j k → R i k)
    (hanti : ∀ i j, R i j → R j i → i = j) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i j, R (e i) (e j) → i.val ≤ j.val := by
  letI : PartialOrder (Fin 4) := {
    le := R
    lt := fun a b => R a b ∧ ¬ R b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := hrefl
    le_trans := htrans
    le_antisymm := hanti }
  letI : Fintype (LinearExtension (Fin 4)) := inferInstanceAs (Fintype (Fin 4))
  let e := Fintype.orderIsoFinOfCardEq (LinearExtension (Fin 4)) (k := 4)
    (by change Fintype.card (Fin 4) = 4; simp)
  exact ⟨e.toEquiv, fun i j h => e.le_iff_le.mp ((toLinearExtension (α := Fin 4)).monotone h)⟩

private theorem digit_upper_of_coordinate_order (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (order : ∀ i j, returnsTo I (e i) (e j) → i.val ≤ j.val) : DigitUpperIn I e := by
  intro a ha i j lt
  by_contra nz
  have le := order i j (leading_supported I ha _ _ nz)
  change j.val < i.val at lt
  omega

/-- An all-singleton leading support admits a triangular order without
permuting the interpretation, its distinguished entry or the markers. -/
theorem digit_upper_of_singleton_support (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j) :
    ∃ e : Fin 4 ≃ Fin 4, DigitUpperIn I e := by
  obtain ⟨e, order⟩ := extend_coordinate_order (returnsTo I) (returns_refl I)
    (fun _ _ _ => returns_trans I) (fun i j h g => singletons i j ⟨g, h⟩)
  exact ⟨e, digit_upper_of_coordinate_order I e order⟩

/-- The first singleton in a triangular order has equal binary diagonals
under strict orientation. -/
theorem ordered_first_binary_eq {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    leading I .t (e 0) (e 0) = leading I .f (e 0) (e 0) := by
  apply sourceSingleton_binary_eq I (e 0) _ h00 hw hs
  intro a ha i ne
  obtain ⟨j, rfl⟩ := e.surjective i
  exact ht a ha j 0 (Fin.pos_iff_ne_zero.mpr (fun eq => ne (congrArg e eq)))

private theorem terminal_single_pad {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (agrees : ∀ i : Fin 4, i.val < 3 →
      leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (a : Sym) (ha : IsDigit a) (hz : leading I a (e 3) (e 3) = 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (F I).mulVecLin (E I).mulVecLin w ((leading I a).mulVecLin x) = 0 := by
  apply SupportedBefore.eq_zero (e := e)
  apply ordered_digit_word_enters ht w (n := 3) _ (fun i _ hi => agrees i hi) hwc
  apply SupportedBefore.mulVec_drop (ht a ha) _ (SupportedBefore.all e x)
  intro i hi
  have eq : i = 3 := Fin.ext hi
  simpa only [eq] using hz

/-- Three matching positions followed by one unequal position are impossible.
If both binary diagonals there are nonzero, an arbitrary trit supplies the
quadratic right pad. Otherwise the zero binary does. -/
theorem no_strict_of_terminal_single_unequal (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (agrees : ∀ i : Fin 4, i.val < 3 → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (unequal : leading I .t (e 3) (e 3) ≠ leading I .f (e 3) (e 3)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  by_cases f : leading I .f (e 3) (e 3) = 0
  · exact no_strict_of_source_binary_padded_bit_model I hw h00
      (pad_bit_model_of_fixed_binary_zero I 6 2 (terminal_single_pad ht agrees .f trivial f))
  · by_cases t : leading I .t (e 3) (e 3) = 0
    · exact no_strict_of_source_binary_one_padded_bit_model I hw h00
        (pad_bit_model_of_fixed_binary_digit I true 6 2 (terminal_single_pad ht agrees .t trivial t))
    · have trits := (ordered_unequal_diagonal_trits ht hw 3 unequal).2 f t
      exact no_strict_of_source_padded_bit_model I hw h00
        (pad_bit_model_of_single_trit I 5 2
          (fun a => terminal_single_pad ht agrees _ (by fin_cases a <;> trivial) (trits a)))

/-- Powers of the middle trit drop one state per copy through any interval
on which its diagonal vanishes. -/
theorem middle_power_supported_before {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) {lo n : ℕ} {x : V4} (hx : SupportedBefore e (lo + n) x)
    (diag : ∀ i : Fin 4, lo ≤ i.val → i.val < lo + n → B I (e i) (e i) = 0) :
    SupportedBefore e lo (B I ^ n *ᵥ x) := by
  induction n generalizing lo with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    apply SupportedBefore.mulVec_drop (ht .d1 trivial) (fun i hi => diag i (by omega) (by omega))
    apply ih
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx
    · intro i hi hn
      exact diag i (by omega) (by omega)

/-- Across two matching intervals separated by zero middle-trit diagonals,
annihilation requires a separate difference threshold in each binary segment. -/
theorem ordered_split_middle_word_zero {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (a m b n : ℕ) (size : a + m + b + n = 4)
    (lower : ∀ i : Fin 4, i.val < a → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (middle : ∀ i : Fin 4, a ≤ i.val → i.val < a + m → leading I .d1 (e i) (e i) = 0)
    (upper : ∀ i : Fin 4, a + m ≤ i.val → i.val < a + m + b →
      leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (right : ∀ i : Fin 4, a + m + b ≤ i.val → leading I .d1 (e i) (e i) = 0)
    (x : V4) (l r : List Bool) (hl : a ≤ l.count true) (hr : b ≤ r.count true) :
    word (F I).mulVecLin (E I).mulVecLin l (B I ^ m *ᵥ
      word (F I).mulVecLin (E I).mulVecLin r (B I ^ n *ᵥ x)) = 0 := by
  have afterRight : SupportedBefore e (a + m + b) (B I ^ n *ᵥ x) := by
    apply middle_power_supported_before ht
    · rw [size]
      exact SupportedBefore.all e x
    · exact fun i hi _ => right i hi
  have afterR := ordered_digit_word_enters ht r afterRight upper hr
  have afterMiddle := middle_power_supported_before ht afterR middle
  apply SupportedBefore.eq_zero (e := e)
  exact ordered_digit_word_enters ht l (lo := 0) (n := a) (by simpa using afterMiddle)
    (fun i _ hi => lower i (by simpa using hi)) hl

/-- Two equal-diagonal states followed by two unequal ones cannot occur.
Two middle trits remove the terminal pair and the remaining action has degree one. -/
theorem no_strict_of_terminal_pair_unequal (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (agrees : ∀ i : Fin 4, i.val < 2 → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (unequal : ∀ i : Fin 4, 2 ≤ i.val → leading I .t (e i) (e i) ≠ leading I .f (e i) (e i)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  classical
  apply no_strict_of_sink_middle_padded_bit_model I hw h00
  apply pad_bit_model_of_right_context_where I 6 2 1 (List.map tritSym) (· == [1, 1])
  intro c _ hc w hwc x
  have eq : c = [1, 1] := beq_iff_eq.mp hc
  subst c
  rw [← difference_word_apply]
  have pad : linearWord I ([1, 1].map tritSym) = B I ^ 2 := by
    simp [AstraC3.linearWord, leading_eval, tritSym, pow_two]
  rw [pad]
  apply SupportedBefore.eq_zero (e := e)
  refine ordered_digit_word_enters ht w (n := 2) ?_ (fun i _ hi => agrees i hi) (by omega)
  exact middle_power_supported_before ht (lo := 2) (n := 2) (SupportedBefore.all e x)
    (fun i hi _ => (ordered_unequal_diagonal_trits ht hw i (unequal i hi)).1)

/-- A terminal run of three unequal positions is impossible. Three middle
trits leave only the first coordinate, where every difference vanishes. -/
theorem no_strict_of_terminal_triple_unequal (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (unequal : ∀ i : Fin 4, 0 < i.val → leading I .t (e i) (e i) ≠ leading I .f (e i) (e i)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  apply no_strict_of_right111_word_zero I hw h00 _ r hs
  intro x w hwc
  apply SupportedBefore.eq_zero (e := e)
  refine ordered_digit_word_enters ht w (n := 1) ?_ ?_ hwc
  · have h := middle_power_supported_before ht (lo := 1) (n := 3) (SupportedBefore.all e x)
      (fun i hi _ => (ordered_unequal_diagonal_trits ht hw i (unequal i hi)).1)
    simpa [pow_succ', ← Matrix.mulVec_mulVec] using h
  · intro i _ hi
    have eq : i = 0 := Fin.ext (by omega)
    rw [eq]
    exact ordered_first_binary_eq ht hw h00 hs

/-- Every strict all-singleton candidate has an unequal binary diagonal
strictly before a matching one in any triangular leading order. -/
theorem strict_ordered_unequal_before_matching {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ i j : Fin 4, i < j ∧
      leading I .t (e i) (e i) ≠ leading I .f (e i) (e i) ∧
      leading I .t (e j) (e j) = leading I .f (e j) (e j) := by
  let agrees := fun i => leading I .t (e i) (e i) = leading I .f (e i) (e i)
  change ∃ i j : Fin 4, i < j ∧ ¬ agrees i ∧ agrees j
  by_contra! noInversion
  have first : agrees 0 := ordered_first_binary_eq ht hw h00 hs
  by_cases h1 : agrees 1
  · by_cases h2 : agrees 2
    · by_cases h3 : agrees 3
      · apply strict_dim4_infinite_bitDegree I hw h00 hs
        refine ⟨4, bitDegree_of_leading_word_zero I 4 ?_⟩
        intro w count
        apply LinearMap.ext
        intro x
        apply SupportedBefore.eq_zero (e := e)
        exact ordered_digit_word_enters ht w (lo := 0) (n := 4) (SupportedBefore.all e x)
          (fun i _ _ => by fin_cases i <;> assumption) count
      · exact no_strict_of_terminal_single_unequal I e ht hw h00
          (fun i hi => by fin_cases i <;> first | assumption | simp at hi) h3 r hs
    · have h3 : ¬ agrees 3 := noInversion 2 3 (by decide) h2
      exact no_strict_of_terminal_pair_unequal I e ht hw h00
        (fun i hi => by fin_cases i <;> first | assumption | simp at hi)
        (fun i hi => by fin_cases i <;> first | assumption | simp at hi) r hs
  · have h2 : ¬ agrees 2 := noInversion 1 2 (by decide) h1
    have h3 : ¬ agrees 3 := noInversion 1 3 (by decide) h1
    exact no_strict_of_terminal_triple_unequal I e ht hw h00
      (fun i hi => by fin_cases i <;> first | assumption | simp at hi) r hs

/-- In the singleton partition the surviving unequal diagonals cannot all
be a terminal run, in any topological order of the digit support. -/
theorem strict_singleton_partition_residual (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ e : Fin 4 ≃ Fin 4, DigitUpperIn I e ∧
      ∃ i j : Fin 4, i < j ∧ leading I .t (e i) (e i) ≠ leading I .f (e i) (e i) ∧
        leading I .t (e j) (e j) = leading I .f (e j) (e j) := by
  obtain ⟨e, ht⟩ := digit_upper_of_singleton_support I singletons
  exact ⟨e, ht, strict_ordered_unequal_before_matching ht hw h00 hs⟩

/-- In the singleton partition a strict interpretation has a digit-support
path from an unequal binary diagonal to an equal one. If there is no such
path, the coordinate order can put every matching state first. -/
theorem strict_singleton_partition_unequal_reaches_equal (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ i j : Fin 4, returnsTo I i j ∧ leading I .t i i ≠ leading I .f i i ∧
      leading I .t j j = leading I .f j j := by
  let agrees (i : Fin 4) := leading I .t i i = leading I .f i i
  change ∃ i j, returnsTo I i j ∧ ¬ agrees i ∧ agrees j
  by_contra noPath
  have noBack (i j) (path : returnsTo I i j) (h : agrees j) : agrees i := by
    by_contra unequal
    exact noPath ⟨i, j, path, unequal, h⟩
  let R (i j : Fin 4) := returnsTo I i j ∨ (agrees i ∧ ¬ agrees j)
  have htrans (i j k : Fin 4) (h : R i j) (g : R j k) : R i k := by
    rcases h with h | ⟨hi, hj⟩ <;> rcases g with g | ⟨hj', hk⟩
    · exact Or.inl (returns_trans I h g)
    · exact Or.inr ⟨noBack i j h hj', hk⟩
    · exact Or.inr ⟨hi, fun hk => hj (noBack j k g hk)⟩
    · exact (hj hj').elim
  have hanti (i j : Fin 4) (h : R i j) (g : R j i) : i = j := by
    rcases h with h | ⟨hi, hj⟩ <;> rcases g with g | ⟨hj', hi'⟩
    · exact singletons i j ⟨g, h⟩
    · exact (hi' (noBack i j h hj')).elim
    · exact (hj (noBack j i g hi)).elim
    · exact (hj hj').elim
  obtain ⟨e, order⟩ := extend_coordinate_order R (fun i => Or.inl (returns_refl I i)) htrans hanti
  have tri := digit_upper_of_coordinate_order I e (fun i j h => order i j (Or.inl h))
  obtain ⟨i, j, before, hi, hj⟩ := strict_ordered_unequal_before_matching tri hw h00 hs
  exact (not_le_of_gt before) (order j i (Or.inr ⟨hj, hi⟩))

end LogicUnity.Lanes.AstraC4
