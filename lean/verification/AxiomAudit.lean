import LogicUnity.Lanes.AstraA6.FirstLimitStable
import LogicUnity.Lanes.AstraA6.FirstLimitTrace
import LogicUnity.Lanes.AstraA6.BORankAmplification
import LogicUnity.Lanes.AstraA6.FiniteArityCalibration
import LogicUnity.Lanes.AstraA6.FiniteArityAbsorption
import LogicUnity.Lanes.AstraA6.FiniteVeblenCoordinates
import LogicUnity.Lanes.AstraA6.SingleArcReflection
import LogicUnity.Lanes.AstraA6.NestedGadgetReflection
import LogicUnity.Lanes.AstraA6.CanonicalNestedEdges
import LogicUnity.Lanes.AstraA6.CanonicalNestedAttainment
import LogicUnity.Lanes.AstraA6.FirstChildNormalForm
import LogicUnity.Lanes.AstraA6.OwnerWindowDescent
import LogicUnity.Lanes.AstraA6.OwnerEscapeActual
import LogicUnity.Lanes.AstraA6.OwnerEscapeWidthRank
import LogicUnity.Lanes.AstraA6.InitChildCompletion
import LogicUnity.Lanes.AstraC4.RegularMiddleExclusion
import LogicUnity.Lanes.AstraC4.MiddleDeterminantExclusion
import LogicUnity.Lanes.AstraC4.ActualPairPosition
import LogicUnity.Lanes.AstraC4.SingletonLinkResidual
import LogicUnity.Lanes.AstraC4.SingletonLinkedPositiveExclusion
import LogicUnity.Lanes.AstraC4.CorankStrict
import LogicUnity.Lanes.AstraC4.CommonBinaryImage
import LogicUnity.Lanes.AstraC4.ObservableKernelLine
import LogicUnity.Lanes.AstraC4.ObservableUnaugmented
import LogicUnity.Lanes.AstraC4.StrictTernaryGeometry
import LogicUnity.Lanes.AstraC4.ExactLeadingExclusion
import LogicUnity.Lanes.AstraC4.TernaryPlaneAction
import LogicUnity.Lanes.AstraC4.TernaryDescentDegree
import LogicUnity.Lanes.AstraC4.SourceBlockDegree
import LogicUnity.Lanes.AstraC4.PersistentLocalDifference
import LogicUnity.Lanes.AstraC4.TwoStatePersistence
import LogicUnity.Lanes.AstraC4.SourceThreeStatePersistence
import LogicUnity.Lanes.AstraC4.SinkSingleton
import LogicUnity.Lanes.AstraC4.ThreeStateSingletonPersistence
import LogicUnity.Lanes.AstraC4.SingularBinaryPlane
import LogicUnity.Lanes.AstraC4.SourceThreeStateSingularBinary
import LogicUnity.Lanes.AstraC4.SourceTernaryPaddedDegree
import LogicUnity.Lanes.AstraC4.SourceRegularExclusion
import LogicUnity.Lanes.AstraC4.SingletonPaddedExclusion
import LogicUnity.Lanes.AstraC4.ThreePlusOneResidual
import LogicUnity.Lanes.AstraC4.TwoPlusTwoExclusion
import LogicUnity.Lanes.AstraC4.SingletonFiltration
import LogicUnity.Lanes.AstraC4.ThreeComponentFiltration
import LogicUnity.Lanes.AstraC4.SplitPrefixBitModel
import LogicUnity.Lanes.AstraC4.PairEndFiltration
import LogicUnity.Lanes.AstraC4.SingletonMixedOffsets
import LogicUnity.Lanes.AstraC4.SourceSingularBinaryOne
import LogicUnity.Lanes.AstraC4.SinkZeroTernaryExclusion
import LogicUnity.Lanes.AstraC4.MarkedDegreeOne
import LogicUnity.Lanes.AstraC4.MarkedDegreeFinite
import LogicUnity.Lanes.AstraC4.MarkedDegreeFiniteCheck
import Lean.Util.CollectAxioms

/-! Typed interface checks keep the recorded conclusions and hypotheses fixed. -/

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  LogicUnity.Lanes.AstraC4 Matrix in
example (F T A B C : Matrix (Fin 4) (Fin 4) ℝ)
    (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rt : T.rank = 3) (ra : A.rank = 3)
    (rb : B.rank = 3) (rc : C.rank = 3) (ff : (F*F).rank = 3) :
    (F*C).rank = (T*A).rank :=
  mixed_rank_balance rel rf rt ra rb rc ff

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    digitRanks I = [3,3,3,3,3] ∧
      (leading I .f * leading I .d2).rank = 2 ∧
      (leading I .t * leading I .d0).rank = 2 :=
  strict_exact_common_rank_two I h00 hw hs rel

open LogicUnity.TrackC LogicUnity.Lanes.AstraC4 in
example {d : ℕ} (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hd : DiagonalDigitLeading I) :
    ∀ r : Rule, ¬ I.StrictlyOrients r :=
  diagonal_digits_no_strict I hw h00 hd

open LogicUnity.TrackC LogicUnity.Lanes.AstraC4 in
example {d : ℕ} (I : MatrixInterp d) :
    (∃ D : ℕ, BitDegree I D) ↔ BitDegree I d := finite_bitDegree_iff I

open LogicUnity.TrackC LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) : ¬ ∃ D : ℕ, BitDegree I D :=
  strict_dim4_infinite_bitDegree I hw h00 hs

open LogicUnity.TrackA LogicUnity.Lanes.OpusA6 LogicUnity.Lanes.AstraA6 in
example {n : ℕ} (hn : 0<n) :
    Raw.case (L n) = .limit ∧ (L n).length = n*(n+4)+5 ∧
      (L n).drop (n*(n+4)+3) = lastTwo n := L_shape_all hn

open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6 LogicUnity.Lanes.AstraA6 in
example (n : ℕ) : Stable (L (n+1)) := L_stable n

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.OpusA6
  LogicUnity.Lanes.AstraA6 in
example : (∃ α, HasRankRaw Named.bo α) ↔
    (∀ i : ℕ, ∃ n ≥ i, 0 < n ∧ ∃ β, HasRankRaw (L n) β) :=
  bo_rank_iff_ranked_firstLimits

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.OpusA6
  LogicUnity.Lanes.AstraA6 in
example (ρ : ℕ → Ordinal.{0})
    (hρ : ∀ n, HasRankRaw (L (n+1)) (ρ n)) : HasRankRaw Named.bo (⨆ n, ρ n) :=
  bo_rank_of_firstLimits ρ hρ

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 in
example {α : Ordinal.{0}} (hα : HasRankRaw Named.bo α) :
    α.cof = Cardinal.aleph0 := bo_rank_has_cofinality_omega hα

open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6 LogicUnity.Lanes.AstraA6 in
example (n : ℕ) (hn : 0 < n) : moves (3*n+4) (paired n) = some (L n) := uniformTrace n hn

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
  LogicUnity.Lanes.AstraA6 in
example {n : ℕ} (hn : 0 < n) {α β : Ordinal.{0}}
    (hα : HasRankRaw (L n) α) (hβ : HasRankRaw (L (n+1)) β) :
    α + Operators.candidate ≤ β := ranked_firstLimits_gain hn hα hβ

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    (leading I .t).mulVecLin.range = (leading I .f).mulVecLin.range :=
  (strict_exact_common_binary_image I h00 hw hs rel).2.1

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    observableReach I (firstCoordinateSeed 3) = ⊤ ∧ observableInvisible I (firstCoordinateSeed 3) = ⊥ :=
  strict_exact_full_observability I hw h00 hs rel

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (hl0 : r ≠ .l0) (hl1 : r ≠ .l1) (hl2 : r ≠ .l2) :
    observableReach I 0 = ⊤ ∧ observableInvisible I 0 = ⊥ :=
  strict_exact_full_unaugmented_observability I hw h00 hs rel hl0 hl1 hl2

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    ∃ L W : Submodule ℝ (Fin 4 → ℝ), Module.finrank ℝ L = 1 ∧
      (leading I .d0).mulVecLin.ker = L ∧ (leading I .d1).mulVecLin.ker = L ∧
      (leading I .d2).mulVecLin.ker = L ∧
      (leading I .f).mulVecLin.range.map (leading I .d0).mulVecLin = W ∧
      ¬ (W.map (leading I .d0).mulVecLin ≤ L) ∧
      ∀ v ∈ L, v ≠ 0 → (∃ i, 0 < v i) ∧ ∃ i, v i < 0 := by
  obtain ⟨L,W,dl,-,-,-,kA,kB,kC,wA,-,-,-,-,-,-,outside,sign⟩ :=
    strict_exact_common_ternary_geometry I h00 hw hs rel
  exact ⟨L,W,dl,kA,kB,kC,wA,outside,sign⟩

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    (connected : ∀ i j : Fin 4, returnsTo I i j) : ∀ r, ¬ I.StrictlyOrients r :=
  strict_connected_leading_dim4_impossible I h00 hw connected

open Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 in
example {α : Ordinal.{0}} (h : HasRankRaw Named.bo α) :
    Operators.candidate * ω ^ (4 : Ordinal.{0}) ≤ α :=
  bo_lower_omega4 h

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (s o : Fin 4) (source : SourceSingleton I s)
    (hclass : ∀ i, InClass I o i ↔ i ≠ s) :
    ((LogicUnity.Lanes.AstraC2.leading I .d1).submatrix s.succAbove s.succAbove).rank = 2 :=
  strict_source_component_middle_rank_two I hw h00 hs s o source hclass

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (o : Fin 4) (e : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hp : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    componentMinor I e .d1 = componentMinor I e .d0 :=
  (persistent_two_state_component_structure I hw h00 hs o e hc hf ht hp).2.2.2.1

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (s o : Fin 4) (source : SourceSingleton I s)
    (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    let D := threeStateDigit I s
    let A := D .d0
    IsCompl A.range A.ker ∧ (∃ x ∈ A.ker, D .t x ≠ D .f x) ∧
      ∀ w : List Bool, 2 ≤ w.count true → ∀ x ∈ A.range,
        DifferenceSpace.word (D .f) (D .t - D .f) w x = 0 :=
  strict_source_three_state_component_structure I hw h00 hs s o source hc hf ht

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (o : Fin 4) (e : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hp : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    (localDigit I o .d1).det = 0 :=
  strict_persistent_twoState_middle_singular I hw h00 hs o e hc hp

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_regular_binary_source_component I hw h00 s o source hc hf ht

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (s o : Fin 4) (source : SourceSingleton I s)
    (hc : ∀ i, InClass I o i ↔ i ≠ s) : (localDigit I o .t).det = 0 :=
  strict_source_three_state_t_singular I hw h00 hs s o source hc

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (diag : leading I .t s s = leading I .f s s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_regular_binary_sink_component I hw h00 s o sink hc diag hf ht

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 in
example {f : O → O} (hf : IsNormal f) (hp : 0 < f 0)
    (he : ∀ z, f z = z → ω ^ z = z) :
    deriv (diagonal (deriv f)) = deriv (diagonal f) :=
  diagonal_deriv_absorption hf hp he

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (s o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    SinkSingleton I s ∧ ¬ SourceSingleton I s ∧
      ((localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0) :=
  strict_dim4_three_plus_one_residual I hw h00 hs s o hc

open LogicUnity.TrackC LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (o : Fin 4) :
    (leadingComponent I o).card ≤ 2 :=
  strict_dim4_component_card_le_two I hw h00 hs o

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 in
example (r : ℕ) {f : O → O} (hf : IsNormal f) (hp : 0 < f 0)
    (he : ∀ z, f z = z → ω ^ z = z) :
    higherDerivative r (deriv f) = higherDerivative r f :=
  higherDerivative_absorption r hf hp he

open Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 in
example {α : O} (h : HasRankRaw Named.bo α) : smallVeblenOrdinal * ω ^ (4 : O) ≤ α :=
  bo_rank_lower_smallVeblen_omega4 h

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (os ot : Fin 4) (distinct : ¬ InClass I os ot)
    (hs : (leadingComponent I os).card = 2) (ht : (leadingComponent I ot).card = 2) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_two_plus_two I hw h00 os ot distinct hs ht

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ i j : Fin 4, returnsTo I i j ∧ leading I .t i i ≠ leading I .f i i ∧
      leading I .t j j = leading I .f j j :=
  strict_singleton_partition_unequal_reaches_equal I singletons hw h00 hs

open LogicUnity.TrackC LogicUnity.Lanes.AstraC4 in
example {d : ℕ} (I : MatrixInterp d) (D : ℕ) :
    BitDegree I D ↔ ∀ m : List Bool, D < m.count true →
      m.length ≤ (d + 1) * (D + 2) - 1 → I.coef m = 0 :=
  bitDegree_iff_bounded_words I D

open LogicUnity.TrackC LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ m : List Bool, m.length ≤ 29 ∧ 5 ≤ m.count true ∧ I.coef m ≠ 0 :=
  strict_dim4_short_difference_witness I hw h00 hs

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  LogicUnity.Lanes.AstraC4 in
example (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle) :
    leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0) ∧
      leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0) ∧
      (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
        bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :=
  ⟨strict_middle_pair_first_matching I hw h00 hs first last middle order o hc,
    strict_three_component_last_singleton_matching I hw h00 hs first middle last order,
    strict_middle_pair_persistent I hw h00 hs first last middle order o hc⟩

open OriginalProblems.Patterns LogicUnity.Lanes.AstraA6 Ordinal in
example {allowed : ℕ → Prop} {R : Rows}
    (hR : presents allowed true R) (h1 : allowed 1)
    {d m x : ℕ} {a : Ordinal.{0}} {b : Fin (d + 1) → Ordinal.{0}}
    (g : NestedGadgetAt (R 1) d m x a b) :
    veblen a 0 = a ∧ (∀ i : Fin (d + 1), nestedPower a i ≤ b i) ∧
      R 1 a (nestedTop a (nestedPower a d) m x) :=
  presented_nested_normalization hR h1 g

open OriginalProblems.Patterns LogicUnity.Lanes.AstraA6 Ordinal in
example {allowed : ℕ → Prop} {R : Rows}
    (hR : presents allowed true R) (h1 : allowed 1)
    {a : Ordinal.{0}} (hg : veblen a 0 = a) (i : ℕ) (c : Ordinal.{0}) :
    R 1 (nestedPower a i + a) c ↔ c = nestedPower a i + a :=
  presented_nested_endpoint_row_iff hR h1 hg i c

open OriginalProblems.Patterns LogicUnity.Lanes.AstraA6 Ordinal in
example {R : Rows} (hR : presents (· ≤ 1) true R)
    {a : Ordinal.{0}} {d m x : ℕ} :
    (∃ b, SignedNestedGadgetAt (R 1) d m x a b) ↔
      veblen a 0 = a ∧ R 1 a (nestedTop a (nestedPower a d) m x) :=
  presented_signed_nested_realization_iff hR (by decide) (fun _ h => h)

/-! Fail verification if a theorem in the new namespaces transitively uses any
axiom beyond Lean's standard classical foundations. This includes `sorryAx`. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[`LogicUnity.Lanes.AstraA6, `LogicUnity.Lanes.AstraC4]
  let required := #[
    `LogicUnity.Lanes.AstraA2.PairMoves.first_copy,
    `LogicUnity.Lanes.AstraA2.PairMoves.second_copy,
    `LogicUnity.Lanes.AstraA6.L_shape_all,
    `LogicUnity.Lanes.AstraA6.L_copyable,
    `LogicUnity.Lanes.AstraA6.L_stable,
    `LogicUnity.Lanes.AstraA6.paired_rank_iff_firstLimit,
    `LogicUnity.Lanes.AstraA6.firstLimit_rank_of_bo,
    `LogicUnity.Lanes.AstraA6.firstLimit_rank_of_unbounded,
    `LogicUnity.Lanes.AstraA6.bo_rank_iSup_firstLimit,
    `LogicUnity.Lanes.AstraA6.bo_rank_iff_unbounded_firstLimits,
    `LogicUnity.Lanes.AstraA6.firstLimit_rank_gain,
    `LogicUnity.Lanes.AstraA6.firstLimit_one_rank,
    `LogicUnity.Lanes.AstraA6.bo_rank_cof,
    `LogicUnity.Lanes.AstraA6.copied_headerShift,
    `LogicUnity.Lanes.AstraA6.completionFold_headerShift,
    `LogicUnity.Lanes.AstraA6.paired_readyTrace,
    `LogicUnity.Lanes.AstraA6.uniformTrace,
    `LogicUnity.Lanes.AstraA6.bo_rank_iff_ranked_firstLimits,
    `LogicUnity.Lanes.AstraA6.bo_rank_of_firstLimits,
    `LogicUnity.Lanes.AstraA6.bo_rank_has_cofinality_omega,
    `LogicUnity.Lanes.AstraA6.ranked_firstLimits_gain,
    `LogicUnity.Lanes.AstraA6.BlockAmplification.E_suffix,
    `LogicUnity.Lanes.AstraA6.BlockAmplification.omega_gain,
    `LogicUnity.Lanes.AstraA6.BlockAmplification.local_shift,
    `LogicUnity.Lanes.AstraA6.BlockAmplification.copied_cut_stable,
    `LogicUnity.Lanes.AstraA6.BlockAmplification.locally_of_stable,
    `LogicUnity.Lanes.AstraA6.BlockAmplification.locally_prefix,
    `LogicUnity.Lanes.AstraA6.BlockAmplification.repeated_block_gain,
    `LogicUnity.Lanes.AstraA6.blockRowsBounded_shift_append,
    `LogicUnity.Lanes.AstraA6.blockRowsBounded_blocks,
    `LogicUnity.Lanes.AstraA6.gainMove,
    `LogicUnity.Lanes.AstraA6.gainMove_below,
    `LogicUnity.Lanes.AstraA6.rank_gadget,
    `LogicUnity.Lanes.AstraA6.gain_node_first,
    `LogicUnity.Lanes.AstraA6.gain_node_second,
    `LogicUnity.Lanes.AstraA6.gain_node_third,
    `LogicUnity.Lanes.AstraA6.PairGainCut.cut_prefix,
    `LogicUnity.Lanes.AstraA6.PairGainCut.cut_move,
    `LogicUnity.Lanes.AstraA6.PairGainCut.pair_shifted_below,
    `LogicUnity.Lanes.AstraA6.PairGainCut.gadget_bounded,
    `LogicUnity.Lanes.AstraA6.PairGainCut.shiftedLimit_one,
    `LogicUnity.Lanes.AstraA6.bo_rank_lower_of_uniform_gain,
    `LogicUnity.Lanes.AstraA6.pair_gain_omega3,
    `LogicUnity.Lanes.AstraA6.x5lim_lower_omega3,
    `LogicUnity.Lanes.AstraA6.ranked_firstLimits_gain_omega3,
    `LogicUnity.Lanes.AstraA6.bo_lower_omega4,
    `LogicUnity.Lanes.AstraC4.mixed_rank_balance,
    `LogicUnity.Lanes.AstraC4.strict_exact_common_rank_two,
    `LogicUnity.Lanes.AstraC4.common_binary_image_of_kernel_action,
    `LogicUnity.Lanes.AstraC4.radix_kernel_action_nonzero,
    `LogicUnity.Lanes.AstraC4.radix_common_binary_image,
    `LogicUnity.Lanes.AstraC4.strict_exact_common_binary_image,
    `LogicUnity.Lanes.AstraC3.observable_cuts_f,
    `LogicUnity.Lanes.AstraC3.observable_cuts_t,
    `LogicUnity.Lanes.AstraC3.observable_cuts_d0,
    `LogicUnity.Lanes.AstraC3.observable_cuts_d1,
    `LogicUnity.Lanes.AstraC3.observable_cuts_d2,
    `LogicUnity.Lanes.AstraC4.observable_cut_data,
    `LogicUnity.Lanes.AstraC4.observableAction_class,
    `LogicUnity.Lanes.AstraC4.observableFunctional_class,
    `LogicUnity.Lanes.AstraC4.rank_from_factored_three_cuts,
    `LogicUnity.Lanes.AstraC4.observable_digit_rank,
    `LogicUnity.Lanes.AstraC4.radix_prefix_balance,
    `LogicUnity.Lanes.AstraC4.no_strict_of_observable_prefixes,
    `LogicUnity.Lanes.AstraC4.strict_exact_observable_dimension,
    `LogicUnity.Lanes.AstraC4.strict_exact_full_observability,
    `LogicUnity.Lanes.AstraC4.strict_exact_unaugmented_observable_dimension,
    `LogicUnity.Lanes.AstraC4.strict_exact_full_unaugmented_observability,
    `LogicUnity.Lanes.AstraC4.no_nonnegative_invariant_ternary_kernel,
    `LogicUnity.Lanes.AstraC4.LinearRadix.restrict,
    `LogicUnity.Lanes.AstraC4.LinearRadix.common_image,
    `LogicUnity.Lanes.AstraC4.LinearRadix.kernel_permutations,
    `LogicUnity.Lanes.AstraC4.LinearRadix.translation_eq,
    `LogicUnity.Lanes.AstraC4.ternary_cycle_contradiction,
    `LogicUnity.Lanes.AstraC4.ternary_cycle_contradiction_of_scalar,
    `LogicUnity.Lanes.AstraC4.translation_unipotent_dim_two,
    `LogicUnity.Lanes.AstraC4.eq_one_and_apply_of_cube_scalar,
    `LogicUnity.Lanes.AstraC4.ternary_kernel_geometry,
    `LogicUnity.Lanes.AstraC4.strict_exact_restricted_radix,
    `LogicUnity.Lanes.AstraC4.leading_two_images_not_le_kernel,
    `LogicUnity.Lanes.AstraC4.strict_exact_common_ternary_geometry,
    `LogicUnity.Lanes.AstraC3.padded_prefix_polynomial,
    `LogicUnity.Lanes.AstraC3.no_strict_of_pad_point_where,
    `LogicUnity.Lanes.AstraC4.strict_exact_ternary_flags,
    `LogicUnity.Lanes.AstraC4.TernaryFlags.binaryTrit,
    `LogicUnity.Lanes.AstraC4.TernaryFlags.tritTrit,
    `LogicUnity.Lanes.AstraC4.TernaryFlags.binaryTritTrit,
    `LogicUnity.Lanes.AstraC4.translation_sq_zero_dim_two,
    `LogicUnity.Lanes.AstraC4.LinearRadix.two_differences_zero_dim_two,
    `LogicUnity.Lanes.AstraC4.LinearRadix.binary_affine_dim_two,
    `LogicUnity.Lanes.AstraC4.ternary_inner_line_geometry,
    `LogicUnity.Lanes.AstraC4.ternary_inner_binary_descent,
    `LogicUnity.Lanes.AstraC4.no_strict_of_binary_trit_moments,
    `LogicUnity.Lanes.AstraC4.no_strict_of_binary_two_trit_moments,
    `LogicUnity.Lanes.AstraC4.pad_model_of_fixed_false_polynomial,
    `LogicUnity.Lanes.AstraC4.pad_model_of_fixed_false_gaps,
    `LogicUnity.Lanes.AstraC4.bitDegree_three_of_binary_flag,
    `LogicUnity.Lanes.AstraC4.strict_exact_inner_bitDegree_three,
    `LogicUnity.Lanes.AstraC4.strict_exact_leading_dim4_impossible,
    `LogicUnity.Lanes.AstraC4.strict_connected_leading_dim4_impossible,
    `LogicUnity.Lanes.AstraC4.dim4_no_strict_iff_nonexact_residual,
    `LogicUnity.Lanes.AstraC4.marked_row_bitDegree_one,
    `LogicUnity.Lanes.AstraC4.diagonal_digits_bitDegree_one,
    `LogicUnity.Lanes.AstraC4.diagonal_digits_no_strict,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.wordSpace_succ,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.stable_at_dimension,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.finite_degree_iff,
    `LogicUnity.Lanes.AstraC4.finite_bitDegree_iff,
    `LogicUnity.Lanes.AstraC4.strict_dim4_infinite_bitDegree,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.word_intertwines,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.wordSpace_le_of_filtration,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.word_mem_then_zero,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.word_eq_zero_of_invariant_submodule,
    `LogicUnity.Lanes.AstraC4.last_mulVec,
    `LogicUnity.Lanes.AstraC4.first_mulVec,
    `LogicUnity.Lanes.AstraC4.bitDegree_of_leading_word_zero,
    `LogicUnity.Lanes.AstraC4.sourceSingleton_seen,
    `LogicUnity.Lanes.AstraC4.sourceSingleton_binary_eq,
    `LogicUnity.Lanes.AstraC4.sourceSingleton_ternary_of_pos,
    `LogicUnity.Lanes.AstraC4.local_det_minor,
    `LogicUnity.Lanes.AstraC4.local_rank_le_minor_add_one,
    `LogicUnity.Lanes.AstraC4.source_local_f_det_ne_zero_of_zero,
    `LogicUnity.Lanes.AstraC4.source_local_middle_det_zero_of_pos,
    `LogicUnity.Lanes.AstraC4.local_regular_word_zero,
    `LogicUnity.Lanes.AstraC4.leading_word_zero_of_source_component,
    `LogicUnity.Lanes.AstraC4.no_strict_of_regular_source_component,
    `LogicUnity.Lanes.AstraC4.strict_source_component_middle_singular,
    `LogicUnity.Lanes.AstraC4.strict_source_component_middle_rank_three,
    `LogicUnity.Lanes.AstraC4.strict_source_component_middle_rank_two,
    `LogicUnity.Lanes.AstraC4.strict_dim4_persistent_local_difference,
    `LogicUnity.Lanes.AstraC4.strict_dim4_persistent_singular_component,
    `LogicUnity.Lanes.AstraC4.componentInclude_at,
    `LogicUnity.Lanes.AstraC4.componentInclude_out,
    `LogicUnity.Lanes.AstraC4.componentProject_include,
    `LogicUnity.Lanes.AstraC4.localDigit_at_component,
    `LogicUnity.Lanes.AstraC4.localDigit_outside,
    `LogicUnity.Lanes.AstraC4.componentProject_digit,
    `LogicUnity.Lanes.AstraC4.componentInclude_digit,
    `LogicUnity.Lanes.AstraC4.componentMinor_linearRadix,
    `LogicUnity.Lanes.AstraC4.local_difference_outside,
    `LogicUnity.Lanes.AstraC4.local_difference_word_outside,
    `LogicUnity.Lanes.AstraC4.componentProject_word,
    `LogicUnity.Lanes.AstraC4.local_bitTerm_zero_of_componentMinor,
    `LogicUnity.Lanes.AstraC4.twoState_local_det_minor,
    `LogicUnity.Lanes.AstraC4.twoState_local_rank_le_minor_add_two,
    `LogicUnity.Lanes.AstraC4.twoState_strict_minor_rank_ge_one,
    `LogicUnity.Lanes.AstraC4.twoState_strict_singular_minor_rank_one,
    `LogicUnity.Lanes.AstraC4.twoState_minor_bijective_of_regular,
    `LogicUnity.Lanes.AstraC4.rank_one_ternary_plane_geometry,
    `LogicUnity.Lanes.AstraC4.incident_plane_binary_descent,
    `LogicUnity.Lanes.AstraC4.incident_plane_two_differences_zero,
    `LogicUnity.Lanes.AstraC4.split_rank_one_ternary_plane,
    `LogicUnity.Lanes.AstraC4.persistent_rank_one_ternary_plane,
    `LogicUnity.Lanes.AstraC4.rank_one_plane_persistent_iff_kernel_disagreement,
    `LogicUnity.Lanes.AstraC4.binary_singular_iff_of_regular_middle,
    `LogicUnity.Lanes.AstraC4.strict_dim4_persistent_component_rank_dichotomy,
    `LogicUnity.Lanes.AstraC4.persistent_two_state_component_structure,
    `LogicUnity.Lanes.AstraC4.threeState_class_range,
    `LogicUnity.Lanes.AstraC4.source_componentProject_digit,
    `LogicUnity.Lanes.AstraC4.threeStateDigit_bijective,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_geometry,
    `LogicUnity.Lanes.AstraC4.three_state_incident_two_differences_zero,
    `LogicUnity.Lanes.AstraC4.nonnegative_nilpotent_zero_column,
    `LogicUnity.Lanes.AstraC4.component_ternary_image_not_le_kernel,
    `LogicUnity.Lanes.AstraC4.three_state_image_ker_compl_of_nonincident,
    `LogicUnity.Lanes.AstraC4.three_state_split_two_differences_zero_on_range,
    `LogicUnity.Lanes.AstraC4.three_state_split_two_differences_zero,
    `LogicUnity.Lanes.AstraC4.three_state_split_persistent_iff_kernel_disagreement,
    `LogicUnity.Lanes.AstraC4.persistent_three_state_component_structure,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_component_structure,
    `LogicUnity.Lanes.AstraC4.componentMinor_persistent_of_local,
    `LogicUnity.Lanes.AstraC4.local_middle_singular_of_persistent,
    `LogicUnity.Lanes.AstraC4.strict_singular_three_state_rank_two,
    `LogicUnity.Lanes.AstraC4.strict_persistent_three_state_component_structure,
    `LogicUnity.Lanes.AstraC4.sinkSingleton_right_marker,
    `LogicUnity.Lanes.AstraC4.sinkSingleton_of_positive_marker_entry,
    `LogicUnity.Lanes.AstraC4.sinkSingleton_seen,
    `LogicUnity.Lanes.AstraC4.sinkSingleton_binary_eq_of_d1_ne_zero,
    `LogicUnity.Lanes.AstraC4.sinkSingleton_unequal_ternary,
    `LogicUnity.Lanes.AstraC4.sinkSingleton_zero_binary_eq,
    `LogicUnity.Lanes.AstraC4.strict_sink_component_middle_rank_two_of_d1_ne_zero,
    `LogicUnity.Lanes.AstraC4.strict_three_state_persistent_of_matching_singleton,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_component_structure,
    `LogicUnity.Lanes.AstraC4.singular_binary_plane_two_differences_zero,
    `LogicUnity.Lanes.AstraC4.strict_twoState_singular_binary_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_persistent_twoState_middle_singular,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_singular_f_split,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_singular_f_regular_t,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_mixed_word_zero,
    `LogicUnity.Lanes.AstraC4.source_word_zero_of_projected_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_padded_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_trit_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_binary_trit_word_zero,
    `LogicUnity.Lanes.AstraC3.no_strict_of_pad_features,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_right_pad,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_single_trit,
    `LogicUnity.Lanes.AstraC4.SparsePadBalance.at_pack_sorted,
    `LogicUnity.Lanes.AstraC4.SparsePadBalance.balanced,
    `LogicUnity.Lanes.AstraC4.SparsePadBalance.covers,
    `LogicUnity.Lanes.AstraC4.SourcePaddedRoutes.valid,
    `LogicUnity.Lanes.AstraC4.SourcePaddedRoutes.shape,
    `LogicUnity.Lanes.AstraC4.SourcePaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SourcePaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.no_strict_of_source_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_regular_binary_source_component,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_t_singular_of_zero_scalar,
    `LogicUnity.Lanes.AstraA6.veblenWith_rebase,
    `LogicUnity.Lanes.AstraA6.diagonal_deriv_absorption,
    `LogicUnity.Lanes.AstraC3.no_strict_of_pad_layout,
    `LogicUnity.Lanes.AstraC4.homogeneous_bitTerm_bottom,
    `LogicUnity.Lanes.AstraC4.homogeneous_bitTerm_leading,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_right_context,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_fixed_binary_zero,
    `LogicUnity.Lanes.AstraC4.LinearRadix.reverse_digits,
    `LogicUnity.Lanes.AstraC4.LinearRadix.image_ker_compl_of_regular_binary_one,
    `LogicUnity.Lanes.AstraC4.LinearRadix.regular_binary_one_geometry,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_singular_t_split,
    `LogicUnity.Lanes.AstraC4.LinearRadix.two_differences_zero_on_binary_one_range,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_t_padded_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_t_binary_pad_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_t_trit_pad_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_regular_f_singular_t_ternary_zero_regular,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_f_padded_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_f_binary_pad_zero,
    `LogicUnity.Lanes.AstraC4.sink_componentInclude_digit,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_trit_word_zero,
    `LogicUnity.Lanes.AstraC4.sink_pad_model_of_trit_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_pad_model,
    `LogicUnity.Lanes.AstraC4.SinkPaddedRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.SinkPaddedRoutes.valid,
    `LogicUnity.Lanes.AstraC4.SinkPaddedRoutes.shape,
    `LogicUnity.Lanes.AstraC4.SinkPaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SinkPaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.valid0,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.valid1,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.valid2,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.valid3,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.valid4,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.shape0,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.shape1,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.shape2,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.shape3,
    `LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes.shape4,
    `LogicUnity.Lanes.AstraC4.no_strict_of_source_binary_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_singular_f_regular_t_source_component,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_t_singular,
    `LogicUnity.Lanes.AstraC4.no_strict_of_regular_binary_sink_component,
    `LogicUnity.Lanes.AstraC4.no_strict_of_regular_binary_sink_component_of_middle_ne_zero,
    `LogicUnity.Lanes.AstraC4.no_strict_of_finite_sink_component_zero_trits,
    `LogicUnity.Lanes.AstraC4.strict_sink_trit_word_zero_on_complement,
    `LogicUnity.Lanes.AstraC4.strict_sink_two_trit_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_two_trit_pad_model,
    `LogicUnity.Lanes.AstraC4.sink_zero_digit_included,
    `LogicUnity.Lanes.AstraC4.strict_sink_singular_middle_two_trit_word_zero,
    `LogicUnity.Lanes.AstraC4.finite_sink_digit_word_zero,
    `LogicUnity.Lanes.AstraC4.sink_regular_middle_digit_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_persistent,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_singular_middle_component,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_regular_binaries,
    `LogicUnity.Lanes.AstraC4.strict_source_not_full_middle_on_common_binary_image,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_f_ternary_endpoints_singular,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_f_common_plane_and_mixed_ranks,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_f_trit_binary_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_source_singular_f_binary_trit_word_zero,
    `LogicUnity.Lanes.AstraC4.no_strict_of_regular_f_singular_t_source_component,
    `LogicUnity.Lanes.AstraC4.strict_source_three_state_binaries_singular,
    `LogicUnity.Lanes.AstraC4.no_strict_of_three_state_source_component,
    `LogicUnity.Lanes.AstraC4.strict_dim4_three_plus_one_residual,
    `LogicUnity.Lanes.AstraC4.no_strict_of_source_binary_one_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_middle_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_right_context_where,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_fixed_binary_digit,
    `LogicUnity.Lanes.AstraC4.sink_digit_coordinate,
    `LogicUnity.Lanes.AstraC4.included_of_sink_zero,
    `LogicUnity.Lanes.AstraC4.sink_included_word,
    `LogicUnity.Lanes.AstraC4.finite_minor_word_zero,
    `LogicUnity.Lanes.AstraC4.no_strict_of_source_both_singular_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.valid0,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.shape0,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.valid1,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.shape1,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.valid2,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.shape2,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.valid3,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.shape3,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.valid4,
    `LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes.shape4,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.valid0,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.shape0,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.allowed0,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.valid1,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.shape1,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.allowed1,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.valid2,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.shape2,
    `LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes.allowed2,
    `LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedRoutes.valid0,
    `LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedRoutes.shape0,
    `LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedRoutes.valid,
    `LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedRoutes.shape,
    `LogicUnity.Lanes.AstraA6.rangeHierarchy_zero,
    `LogicUnity.Lanes.AstraA6.rangeHierarchy_succ,
    `LogicUnity.Lanes.AstraA6.rangeHierarchy_limit,
    `LogicUnity.Lanes.AstraA6.rangeHierarchy_eq_of_first,
    `LogicUnity.Lanes.AstraA6.diagonal_deriv_fixes_base,
    `LogicUnity.Lanes.AstraA6.rangeHierarchy_stages,
    `LogicUnity.Lanes.AstraA6.rangeHierarchy_diag_normal,
    `LogicUnity.Lanes.AstraA6.higherDerivative_step,
    `LogicUnity.Lanes.AstraA6.higherDerivative_absorption,
    `LogicUnity.Lanes.AstraA6.higherDerivative_stages_absorption,
    `LogicUnity.Lanes.AstraA6.deriv_Sd,
    `LogicUnity.Lanes.AstraA6.deriv_Lv_succ,
    `LogicUnity.Lanes.AstraA6.Lv_eq_rangeHierarchy_limit,
    `LogicUnity.Lanes.AstraA6.Sd_succ_eq_rangeHierarchy,
    `LogicUnity.Lanes.AstraA6.deriv_Sd_iterate,
    `LogicUnity.Lanes.AstraA6.P_eq_rangeHierarchy,
    `LogicUnity.Lanes.AstraA6.rangeHierarchy_omega_interleaves,
    `LogicUnity.Lanes.AstraA6.candidate_eq_iSup_higherDerivative,
    `LogicUnity.Lanes.AstraA6.finiteVeblen_eq_rangeHierarchy,
    `LogicUnity.Lanes.AstraA6.finiteVeblen_block,
    `LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading,
    `LogicUnity.Lanes.AstraA6.finiteVeblen_delete_zero,
    `LogicUnity.Lanes.AstraA6.P_eq_finiteVeblen,
    `LogicUnity.Lanes.AstraA6.candidate_eq_iSup_finiteVeblen,
    `LogicUnity.Lanes.AstraA6.candidate_eq_smallVeblenOrdinal,
    `LogicUnity.Lanes.AstraA6.bo_rank_lower_smallVeblen_omega4,
    `LogicUnity.Lanes.AstraC4.sink_pad_model_of_left_context,
    `LogicUnity.Lanes.AstraC4.sink_word_enters_component,
    `LogicUnity.Lanes.AstraC4.regular_endpoint_images,
    `LogicUnity.Lanes.AstraC4.binary_plane_word_zero,
    `LogicUnity.Lanes.AstraC4.singular_component_mixed_ranks,
    `LogicUnity.Lanes.AstraC4.common_binary_plane_trit_bounds,
    `LogicUnity.Lanes.AstraC4.no_strict_of_three_state_sink_component,
    `LogicUnity.Lanes.AstraC4.no_strict_of_three_plus_one,
    `LogicUnity.Lanes.AstraC4.strict_dim4_component_card_le_two,
    `LogicUnity.Lanes.AstraC4.LinearRadix.three_differences_zero_of_common_kernel,
    `LogicUnity.Lanes.AstraC4.strict_sink_not_full_middle_on_common_binary_image,
    `LogicUnity.Lanes.AstraC4.strict_sink_both_singular_ternary_endpoints,
    `LogicUnity.Lanes.AstraC4.strict_sink_singular_mixed_ranks,
    `LogicUnity.Lanes.AstraC4.strict_sink_singular_matched_trit_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_both_singular_two_middle_word_zero,
    `LogicUnity.Lanes.AstraC4.regular_middle_common_kernel,
    `LogicUnity.Lanes.AstraC4.strict_sink_both_singular_middle_regular,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_both_singular_binaries,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_singular_f_split,
    `LogicUnity.Lanes.AstraC4.strict_three_state_middle_rank_two_of_one_singular,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_singular_f_regular_t,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_mixed_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_regular_f_singular_t,
    `LogicUnity.Lanes.AstraC4.strict_three_state_singular_t_word_zero_on_range,
    `LogicUnity.Lanes.AstraC4.strict_three_state_singular_t_split,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_singular_f_word_products,
    `LogicUnity.Lanes.AstraC4.strict_sink_three_state_singular_t_word_products,
    `LogicUnity.Lanes.AstraC4.strict_sink_singular_f_left_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_singular_f_middle_pad_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_singular_t_left_word_zero,
    `LogicUnity.Lanes.AstraC4.strict_sink_singular_t_middle_pad_zero,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_singular_f_regular_t,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_regular_f_singular_t,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_binary_zero_middle_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_binary_one_middle_padded_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_left_binary_zero_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_sink_left_binary_one_bit_model,
    `LogicUnity.Lanes.AstraC4.SinkBinaryZeroMiddlePaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SinkBinaryOneMiddlePaddedRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SinkBinaryZeroMiddlePaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.SinkBinaryOneMiddlePaddedRoutes.positive,
    `LogicUnity.Lanes.AstraC4.SinkBinaryZeroMiddlePaddedRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.SinkBinaryOneMiddlePaddedRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.SinkBinaryZeroMiddlePaddedRoutes.valid,
    `LogicUnity.Lanes.AstraC4.SinkBinaryOneMiddlePaddedRoutes.valid,
    `LogicUnity.Lanes.AstraC4.SinkBinaryZeroMiddlePaddedRoutes.shape,
    `LogicUnity.Lanes.AstraC4.SinkBinaryOneMiddlePaddedRoutes.shape,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes.valid,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes.shape,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes.positive,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes.valid,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes.shape,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes.uses,
    `LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes.positive,
    `LogicUnity.Lanes.AstraA6.singleArc_isLeast,
    `LogicUnity.Lanes.AstraA6.bridge_positive_shape,
    `LogicUnity.Lanes.AstraA6.bridge_zero_shape,
    `LogicUnity.Lanes.AstraA6.square_reach_iff,
    `LogicUnity.Lanes.AstraA6.reach_bounded_below_gamma,
    `LogicUnity.Lanes.AstraA6.square_le_of_partner_factor,
    `LogicUnity.Lanes.AstraA6.square_le_partner,
    `LogicUnity.Lanes.AstraA6.gamma_gadget_iff,
    `LogicUnity.Lanes.AstraA6.bridge_gamma_gadget,
    `LogicUnity.Lanes.AstraA6.singleArc_reach_ceiling,
    `LogicUnity.Lanes.AstraC4.LinearRadix.singular_middle_plane_diagonal,
    `LogicUnity.Lanes.AstraC4.twoState_strict_f_square_ne_zero,
    `LogicUnity.Lanes.AstraC4.twoState_strict_singular_f_split,
    `LogicUnity.Lanes.AstraC4.twoState_singular_binary_padding,
    `LogicUnity.Lanes.AstraC4.twoState_singular_binary_difference_powers,
    `LogicUnity.Lanes.AstraC4.twoState_singular_binary_persistent_iff,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.word_zero_between_pads_of_intertwines,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.word_right_pad_zero,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.word_left_pad_zero,
    `LogicUnity.Lanes.AstraC4.two_state_components_disjoint,
    `LogicUnity.Lanes.AstraC4.two_component_order_or_swap,
    `LogicUnity.Lanes.AstraC4.two_component_word_zero_between_optional_digits,
    `LogicUnity.Lanes.AstraC4.two_component_word_zero_between_digits,
    `LogicUnity.Lanes.AstraC4.persistent_two_state_ternary_annihilation,
    `LogicUnity.Lanes.AstraC4.strict_two_plus_two_regular_word_zero_between_trits,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_two_sided_trits_where,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_two_sided_trits,
    `LogicUnity.Lanes.AstraC4.two_state_minor_word_zero_of_nonpersistent,
    `LogicUnity.Lanes.AstraC4.strict_persistent_two_state_trit_or_binary_pad,
    `LogicUnity.Lanes.AstraC4.no_strict_of_two_plus_two_persistent_source_finite_sink,
    `LogicUnity.Lanes.AstraC4.no_strict_of_two_plus_two_finite_source_persistent_sink,
    `LogicUnity.Lanes.AstraC4.no_strict_of_two_plus_two_finite_components,
    `LogicUnity.Lanes.AstraC4.strict_two_plus_two_components_persistent,
    `LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes.uses,
    `LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes.positive,
    `LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes.valid,
    `LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes.shape,
    `LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes.admitted,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes.uses,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes.positive,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes.valid,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes.shape,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes.admitted,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperUpperTritRoutes.uses,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperUpperTritRoutes.positive,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperUpperTritRoutes.flatten_chunks,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperUpperTritRoutes.valid,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperUpperTritRoutes.shape,
    `LogicUnity.Lanes.AstraC4.TwoSidedUpperUpperTritRoutes.admitted,
    `LogicUnity.Lanes.AstraC4.no_strict_of_lower_upper_trit_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_upper_upper_trit_bit_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_upper_lower_trit_bit_model,
    `LogicUnity.Lanes.AstraC4.strict_distinct_components_f_regular_or,
    `LogicUnity.Lanes.AstraC4.two_sided_word_of_singular_pad,
    `LogicUnity.Lanes.AstraC4.persistent_two_state_trit_words_zero,
    `LogicUnity.Lanes.AstraC4.no_strict_of_two_persistent_two_state_components,
    `LogicUnity.Lanes.AstraC4.no_strict_of_two_plus_two,
    `LogicUnity.Lanes.AstraA6.nested_base_gamma,
    `LogicUnity.Lanes.AstraA6.nested_partner_bounds,
    `LogicUnity.Lanes.AstraA6.nested_reach_power_top,
    `LogicUnity.Lanes.AstraA6.nested_power_realization,
    `LogicUnity.Lanes.AstraA6.nested_realization_iff,
    `LogicUnity.Lanes.AstraC4.SupportedBefore.mono,
    `LogicUnity.Lanes.AstraC4.SupportedBefore.all,
    `LogicUnity.Lanes.AstraC4.SupportedBefore.eq_zero,
    `LogicUnity.Lanes.AstraC4.SupportedBefore.mulVec,
    `LogicUnity.Lanes.AstraC4.SupportedBefore.mulVec_drop,
    `LogicUnity.Lanes.AstraC4.difference_word_supported_before,
    `LogicUnity.Lanes.AstraC4.ordered_digit_word_enters,
    `LogicUnity.Lanes.AstraC4.ordered_unequal_diagonal_trits,
    `LogicUnity.Lanes.AstraC4.digit_upper_of_singleton_support,
    `LogicUnity.Lanes.AstraC4.ordered_first_binary_eq,
    `LogicUnity.Lanes.AstraC4.no_strict_of_terminal_single_unequal,
    `LogicUnity.Lanes.AstraC4.middle_power_supported_before,
    `LogicUnity.Lanes.AstraC4.ordered_split_middle_word_zero,
    `LogicUnity.Lanes.AstraC4.no_strict_of_terminal_pair_unequal,
    `LogicUnity.Lanes.AstraC4.no_strict_of_terminal_triple_unequal,
    `LogicUnity.Lanes.AstraC4.strict_ordered_unequal_before_matching,
    `LogicUnity.Lanes.AstraC4.strict_singleton_partition_residual,
    `LogicUnity.Lanes.AstraC4.strict_singleton_partition_unequal_reaches_equal,
    `LogicUnity.Lanes.AstraC4.no_strict_of_right111_word_zero,
    `LogicUnity.Lanes.AstraC4.three_component_product_zero,
    `LogicUnity.Lanes.AstraC4.three_component_padded_word_zero,
    `LogicUnity.Lanes.AstraC4.no_strict_of_rightmost_pair_matching_singletons,
    `LogicUnity.Lanes.AstraC4.no_strict_of_leftmost_pair_matching_singletons,
    `LogicUnity.Lanes.AstraC4.pad_bit_model_of_split_prefix,
    `LogicUnity.Lanes.AstraC4.split_prefix_model_of_ordered_middle_pads,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.next_eq_finiteNext,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.wordSpace_zero_eq_shortSpace,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.finiteSpaces_eq_wordSpace,
    `LogicUnity.Lanes.AstraC4.DifferenceSpace.degreeLE_iff_bounded_words,
    `LogicUnity.Lanes.AstraC4.bitDegree_iff_bounded_words,
    `LogicUnity.Lanes.AstraC4.finite_bitDegree_iff_bounded_words,
    `LogicUnity.Lanes.AstraC4.strict_dim4_short_difference_witness,
    `LogicUnity.Lanes.AstraC4.no_strict_of_middle_pair_nonpersistent,
    `LogicUnity.Lanes.AstraC4.no_strict_of_middle_pair_unequal_first,
    `LogicUnity.Lanes.AstraC4.strict_middle_pair_split_models,
    `LogicUnity.Lanes.AstraC4.strict_leftmost_pair_singleton_pattern,
    `LogicUnity.Lanes.AstraC4.strict_rightmost_pair_singleton_link,
    `LogicUnity.Lanes.AstraC4.strict_rightmost_pair_pair_link,
    `LogicUnity.Lanes.AstraC4.strict_middle_pair_adjacent_links,
    `LogicUnity.Lanes.AstraC4.strict_leftmost_pair_adjacent_links,
    `LogicUnity.Lanes.AstraC4.homogeneous_split_zero_of_leading,
    `LogicUnity.Lanes.AstraC4.fullSplit_value_expand,
    `LogicUnity.Lanes.AstraC4.fullSplitCoefficient_zero_of_leading,
    `LogicUnity.Lanes.AstraC4.fullSplitCoefficient_gap_zero_of_leading,
    `LogicUnity.Lanes.AstraC4.singleton_affine_model_of_leading_split,
    `LogicUnity.Lanes.AstraC4.singleton_affine_model_of_leading_splits,
    `LogicUnity.Lanes.AstraC4.regular_middle_pair_joint_affine_eval,
    `LogicUnity.Lanes.AstraC4.regular_middle_pair_mixed_trits_agree,
    `LogicUnity.Lanes.AstraC4.regular_middle_pair_mixed_tail_agree,
    `LogicUnity.Lanes.AstraC4.strict_regular_middle_shared_model,
    `LogicUnity.Lanes.AstraC4.no_strict_of_regular_middle_pair,
    `LogicUnity.Lanes.AstraC4.no_persistent_twoState_both_binary_singular,
    `LogicUnity.Lanes.AstraC4.no_strict_of_persistent_matching_middle_pair,
    `LogicUnity.Lanes.AstraC4.fullSplitCoefficient_gap_agrees_of_leading,
    `LogicUnity.Lanes.AstraC4.singleton_affine_model_of_ordered_middle_pad,
    `LogicUnity.Lanes.AstraC4.ordered_singleton_mixed_coefficients,
    `LogicUnity.Lanes.AstraA6.nested_partner_reach_iff,
    `LogicUnity.Lanes.AstraA6.signed_nested_realization_iff,
    `LogicUnity.Lanes.AstraA6.presented_nested_normalization,
    `LogicUnity.Lanes.AstraA6.presented_nested_partner_ceiling,
    `LogicUnity.Lanes.AstraA6.presented_nested_endpoint_row_iff,
    `LogicUnity.Lanes.AstraA6.presented_nested_high_row_iff,
    `LogicUnity.Lanes.AstraA6.presented_nested_top_row_iff,
    `LogicUnity.Lanes.OpusA3.protected_reach_block,
    `LogicUnity.Lanes.AstraA6.presented_nested_partner_attainment,
    `LogicUnity.Lanes.AstraA6.presented_nested_attained_row_iff,
    `LogicUnity.Lanes.AstraA6.presented_signed_nested_realization_iff,
    `LogicUnity.Lanes.AstraA6.presented_nested_signed_minimizer,
    `LogicUnity.Lanes.AstraA6.first_limit_child_normal_form,
    `LogicUnity.Lanes.AstraA6.first_limit_child_opens_window,
    `LogicUnity.Lanes.AstraA6.owner_window_positive_step,
    `LogicUnity.Lanes.AstraA6.owner_singleton_window_boundary,
    `LogicUnity.Lanes.AstraA6.shifted_successor_boundary,
    `LogicUnity.Lanes.AstraA6.L_prefix_owner_chain,
    `LogicUnity.TrackC.Moments4.no_strict_of_bitDegree4]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem declaration: {name}"
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration in the formalization: {name}"
      if let .thmInfo _ := info then
        let axioms ← collectAxioms name
        let unexpected := axioms.filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {name}: {unexpected}"
        checked := checked + 1
  if checked == 0 then
    throwError "The formalization audit did not find any target theorems"
  logInfo m!"Axiom audit passed for {checked} theorems; allowed axioms: propext, Classical.choice, Quot.sound"
