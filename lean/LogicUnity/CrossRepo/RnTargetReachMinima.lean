import LogicUnity.CrossRepo.RnSerialMinima
import Proofs.N61.TwoBlockReflection
import Proofs.N61.AdditiveShort

/-!
# Simultaneous minima with first-row links from second-row targets to the top

A proper second-row target need not be greatest. It suffices that it reaches
the greatest point by row one. The interpolation law for row two uses this
first-row reach to retain the edge when its target is minimized.
The statement includes arbitrary many proper second-row targets and genuine
first-row edges between their blocks. All covers are positive.
-/

namespace LogicUnity.CrossRepo.RnTargetReachMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnSerialMinima
open Proofs.N61

/-- A two-block existential-universal sentence passes upward through a
first-row elementary inclusion, when its existential witness is already below
the smaller bound. -/
theorem sigma_two_up_of_rowOne
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {a b : Ord} (hab : rows 1 a b)
    {n m l : ℕ} {p : Matrix} {v : ℕ → Ord}
    (hp : p.inScope ([m, l].sum + n)) (hv : ∀ i < n, v i < a)
    (hs : sigma rows allowed additive a p [m, l] v) :
    sigma rows allowed additive b p [m, l] v := by
  have H := (hR.2 1 Nat.one_pos h1 a b).1 hab
  obtain ⟨w, hw, hW⟩ := sigma_two.mp hs
  refine sigma_two.mpr ⟨w, fun j => (hw j).trans_le H.1, ?_⟩
  intro u hu
  by_contra hn
  have hscope : p.inScope ([l].sum + (m + n)) := by
    simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc, add_left_comm] using hp
  have hv' : ∀ i < m + n, push m w v i < a := by
    intro i hi
    unfold push
    split
    · exact hw _
    · exact hv _ (by omega)
  have hB : sigma rows allowed additive b p [l] (push m w v) := by
    exact ⟨u, hu, hn⟩
  have hA := (H.2 [l] (by simp) (m + n) p hscope (push m w v) hv').mpr hB
  obtain ⟨z, hz, hZ⟩ := hA
  exact hZ (hW z hz)

/-- Row two restricts to an intermediate target that reaches the old target
by row one. This works in every admitted signature, including addition. -/
theorem rowTwo_between_of_rowOne
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {a b c : Ord} (hab : a ≤ b) (hac : rows 2 a c) (hbc : rows 1 b c) :
    rows 2 a b := by
  have H := (hR.2 2 (by decide) h2 a c).1 hac
  have HC := (hR.2 1 Nat.one_pos h1 b c).1 hbc
  have hAB := rowOne_between hR h1 hab HC.1 (first_of_second hR h1 h2 hac)
  have HAB := (hR.2 1 Nat.one_pos h1 a b).1 hAB
  refine (hR.2 2 (by decide) h2 a b).2 ⟨hab, ?_⟩
  intro ks hks n p hp v hv
  rcases ks with (_ | ⟨m, (_ | ⟨l, (_ | ⟨j, js⟩)⟩)⟩)
  · exact Iff.rfl
  · exact HAB.2 [m] (by simp) n p hp v hv
  · constructor
    · exact sigma_two_up_of_rowOne hR h1 hAB hp hv
    · intro hs
      have hC := sigma_two_up_of_rowOne hR h1 hbc hp
        (fun i hi => (hv i hi).trans_le hab) hs
      exact (H.2 [m, l] (by simp) n p hp v hv).mpr hC
  · simp at hks

/-- Every proper second-row target is greatest or has a required first-row
edge to the greatest point. Row-one constraints elsewhere remain arbitrary. -/
def TargetsReachTop (P : Pat2) (d : Fin P.n) : Prop :=
  ∀ i j, i < j → P.rel 2 i j → j = d ∨ P.rel 1 j d

theorem targetsReachTop_of_secondTargetsTop {P : Pat2} {d : Fin P.n}
    (h : SecondTargetsTop P d) : TargetsReachTop P d :=
  fun i j hij hrel => Or.inl (h i j hij hrel)

theorem target_reaches_top_of_cov
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {d : Fin P.n} (ht : TargetsReachTop P d)
    {f : Fin P.n → Ord} (hf : Cov rows P f)
    {i j : Fin P.n} (hij : i < j) (hrel : P.rel 2 i j) :
    rows 1 (f j) (f d) := by
  rcases ht i j hij hrel with rfl | hjd
  · exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
  · exact hf.2 1 (Or.inl rfl) j d hjd

/-- Joint coordinate minima for diagrams with target-to-top first-row links. -/
theorem minimumMap_cov_of_targetsReachTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d) :
    Cov rows P (minimumMap rows P) := by
  refine ⟨minimumMap_strictMono hne, ?_⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumMap_preserves_first hR h1 hne hij
  · rcases eq_or_lt_of_le (second_index_le hR h2 hne hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · obtain ⟨f, hf, hfi⟩ := leastVal_attained i hne
      change f i = minimumMap rows P i at hfi
      have hpair := hf.2 2 (Or.inr rfl) i j hij
      have hjd := target_reaches_top_of_cov hR h1 h2 ht hf hlt hij
      have hid := rowOne_transitive hR h1 (first_of_second hR h1 h2 hpair) hjd
      have hfd := minimizing_source_attains_top hR h1 h2 d hd hf hfi hid
      have hμjd : rows 1 (minimumMap rows P j) (minimumMap rows P d) := by
        rcases ht i j hlt hij with rfl | hrel
        · exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
        · exact minimumMap_preserves_first hR h1 hne hrel
      have hμjf : rows 1 (minimumMap rows P j) (f j) :=
        rowOne_between hR h1 (minimumMap_le hf j) (hf.1.monotone (hd j))
          (by simpa only [hfd] using hμjd)
      apply rowTwo_between_of_rowOne hR h1 h2
        ((minimumMap_strictMono hne).monotone hlt.le) ?_ hμjf
      simpa only [hfi] using hpair

theorem isLeast_of_targetsReachTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  minimumMap_isLeast_of_cov (minimumMap_cov_of_targetsReachTop hR h1 h2 hne d hd ht)

theorem unique_of_targetsReachTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d)
    {g : Fin P.n → Ord} (hg : IsLeast {f | Cov rows P f} g) :
    g = minimumMap rows P :=
  hg.unique (isLeast_of_targetsReachTop hR h1 h2 hne d hd ht)

/-- The same interacting-target minimum theorem above an arbitrary anchor. -/
theorem minimumAbove_cov_of_targetsReachTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d) :
    CovAbove rows P a (minimumAbove rows P a) := by
  refine ⟨⟨minimumAbove_strictMono hne, ?_⟩, anchor_lt_minimumAbove hne⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumAbove_preserves_first hR h1 hne hij
  · have hplain : ∃ f, Cov rows P f := by
      obtain ⟨f, hf⟩ := hne
      exact ⟨f, hf.1⟩
    rcases eq_or_lt_of_le (second_index_le hR h2 hplain hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · obtain ⟨f, hf, hfi⟩ := minimumAbove_attained hne i
      have hpair := hf.1.2 2 (Or.inr rfl) i j hij
      have hjd := target_reaches_top_of_cov hR h1 h2 ht hf.1 hlt hij
      have hid := rowOne_transitive hR h1 (first_of_second hR h1 h2 hpair) hjd
      have hfd : f d = minimumAbove rows P a d := by
        apply le_antisymm ?_ (minimumAbove_le hf d)
        apply minimumAbove_row_cap hR h1 h2 Nat.one_pos h1 hne d hd i
        simpa only [hfi] using hid
      have hμjd : rows 1 (minimumAbove rows P a j) (minimumAbove rows P a d) := by
        rcases ht i j hlt hij with rfl | hrel
        · exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
        · exact minimumAbove_preserves_first hR h1 hne hrel
      have hμjf : rows 1 (minimumAbove rows P a j) (f j) :=
        rowOne_between hR h1 (minimumAbove_le hf j) (hf.1.1.monotone (hd j))
          (by simpa only [hfd] using hμjd)
      apply rowTwo_between_of_rowOne hR h1 h2
        ((minimumAbove_strictMono hne).monotone hlt.le) ?_ hμjf
      simpa only [hfi] using hpair

theorem isLeastAbove_of_targetsReachTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  ⟨minimumAbove_cov_of_targetsReachTop hR h1 h2 hne d hd ht,
    fun _ hf => minimumAbove_le hf⟩

/-- Finite serial compositions of blocks whose proper row-two targets
reach their own greatest points by row one. -/
inductive ReachSerial : Pat2 → Prop where
  | block {P : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
      (ht : TargetsReachTop P d) : ReachSerial P
  | sum {P Q : Pat2} (hp : ReachSerial P) (hq : ReachSerial Q) : ReachSerial (sumPat P Q)

theorem ReachSerial.nonempty {P : Pat2} (h : ReachSerial P) : 0 < P.n := by
  induction h with
  | block d _ _ => exact (Nat.zero_le d.val).trans_lt d.isLt
  | sum _ _ ih _ => exact ih.trans_le (Nat.le_add_right _ _)

theorem ReachSerial.greatest {P : Pat2} (h : ReachSerial P) : ∃ d : Fin P.n, ∀ i, i ≤ d := by
  have hp := h.nonempty
  refine ⟨⟨P.n - 1, by omega⟩, ?_⟩
  intro i
  have hi := i.isLt
  change i.val ≤ P.n - 1
  omega

/-- Relative pointwise leastness is closed under every finite serial composition. -/
theorem reachSerial_exists_isLeastAbove
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : ReachSerial P) {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) :
    ∃ f, IsLeast {f | CovAbove rows P a f} f := by
  induction hS generalizing a with
  | block d hd ht =>
    exact ⟨_, isLeastAbove_of_targetsReachTop hR h1 h2 hne d hd ht⟩
  | @sum P Q hP hQ ihP ihQ =>
    obtain ⟨h, hh⟩ := hne
    obtain ⟨f, hf⟩ := ihP ⟨h ∘ Fin.castAdd Q.n, cov_sum_left hh.1, fun i => hh.2 _⟩
    obtain ⟨d, hd⟩ := hP.greatest
    have hright : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh.1,
        fun j => (hf.2 ⟨cov_sum_left hh.1, fun i => hh.2 _⟩ d).trans_lt
          (cov_sum_separated hh.1 d j)⟩
    obtain ⟨g, hg⟩ := ihQ hright
    exact ⟨_, isLeastAbove_sum_of_isLeastAbove d hd hf hg⟩

/-- Coordinate minima are attained simultaneously for every coverable serial
composition, without an independent minimum or comparison supplier. -/
theorem reachSerial_exists_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : ReachSerial P) (hne : ∃ f, Cov rows P f) :
    ∃ f, IsLeast {f | Cov rows P f} f := by
  induction hS with
  | block d hd ht =>
    exact ⟨_, isLeast_of_targetsReachTop hR h1 h2 hne d hd ht⟩
  | @sum P Q hP hQ ihP _ =>
    obtain ⟨h, hh⟩ := hne
    obtain ⟨f, hf⟩ := ihP ⟨_, cov_sum_left hh⟩
    obtain ⟨d, hd⟩ := hP.greatest
    have hright : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh,
        fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
    obtain ⟨g, hg⟩ := reachSerial_exists_isLeastAbove hR h1 h2 hQ hright
    exact ⟨_, isLeast_sum_of_isLeastAbove d hd hf hg⟩

theorem reachSerial_minimumAbove_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : ReachSerial P) {a : Ord} (hne : ∃ f, CovAbove rows P a f) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) := by
  obtain ⟨f, hf⟩ := reachSerial_exists_isLeastAbove hR h1 h2 hS hne
  have heq : minimumAbove rows P a = f := by
    apply le_antisymm (minimumAbove_le hf.1)
    intro i
    obtain ⟨g, hg, hgi⟩ := minimumAbove_attained hne i
    exact (hf.2 hg i).trans_eq hgi
  rw [heq]
  exact hf

theorem reachSerial_minimumMap_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : ReachSerial P) (hne : ∃ f, Cov rows P f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) := by
  obtain ⟨f, hf⟩ := reachSerial_exists_isLeast hR h1 h2 hS hne
  have heq : minimumMap rows P = f := by
    apply le_antisymm (minimumMap_le hf.1)
    intro i
    obtain ⟨g, hg, hgi⟩ := leastVal_attained i hne
    exact (hf.2 hg i).trans_eq hgi
  rw [heq]
  exact hf

/-- Constructor formula for two arbitrary serial composites. -/
theorem reachSerial_minimumMap_sum
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P Q : Pat2} (hP : ReachSerial P) (hQ : ReachSerial Q)
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ h, Cov rows (sumPat P Q) h) :
    minimumMap rows (sumPat P Q) =
      joinMap (minimumMap rows P) (minimumAbove rows Q (minimumMap rows P d)) := by
  have hpne : ∃ f, Cov rows P f := by
    obtain ⟨h, hh⟩ := hne
    exact ⟨_, cov_sum_left hh⟩
  have hf := reachSerial_minimumMap_isLeast hR h1 h2 hP hpne
  have hqne : ∃ g, CovAbove rows Q (minimumMap rows P d) g := by
    obtain ⟨h, hh⟩ := hne
    exact ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh,
      fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
  exact (reachSerial_minimumMap_isLeast hR h1 h2 (.sum hP hQ) hne).unique
    (isLeast_sum_of_isLeastAbove d hd hf (reachSerial_minimumAbove_isLeast hR h1 h2 hQ hqne))


/-- The prior common-top serial fragment is included in this larger class. -/
theorem reachSerial_of_serial {P : Pat2} (h : RnSerialMinima.Serial P) :
    ReachSerial P := by
  induction h with
  | block d hd ht =>
    exact .block d hd (targetsReachTop_of_secondTargetsTop ht)
  | sum _ _ ihP ihQ => exact .sum ihP ihQ

/-- A full forward first row supplies every target-to-top link. -/
theorem targetsReachTop_of_firstChain {P : Pat2} (d : Fin P.n)
    (hd : ∀ j, j ≤ d) (hchain : ∀ i j, i ≤ j → P.rel 1 i j) :
    TargetsReachTop P d :=
  fun _ j _ _ => Or.inr (hchain j d (hd j))

end LogicUnity.CrossRepo.RnTargetReachMinima

#print axioms LogicUnity.CrossRepo.RnTargetReachMinima.rowTwo_between_of_rowOne
#print axioms LogicUnity.CrossRepo.RnTargetReachMinima.minimumMap_cov_of_targetsReachTop
#print axioms LogicUnity.CrossRepo.RnTargetReachMinima.minimumAbove_cov_of_targetsReachTop

#print axioms LogicUnity.CrossRepo.RnTargetReachMinima.reachSerial_minimumMap_sum
