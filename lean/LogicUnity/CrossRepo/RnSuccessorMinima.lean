import LogicUnity.CrossRepo.RnWrappingMinima

/-!
# Pointwise minima under isolated successor extensions

Appending a greatest point with no new positive resemblance requirements
preserves the complete minimum map and its realization property. This gives
an equivalence of pointwise-least-cover existence, not only the scalar extent
successor law. Iterating the constructor adds any finite isolated tail.
All statements concern positive diagrams; absent edges are not negations.
-/

namespace LogicUnity.CrossRepo.RnSuccessorMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnFirstPairMinima

/-- Every pointwise least positive cover is the coordinate-minimum vector. -/
theorem isLeast_eq_minimumMap {rows : Rows} {P : Pat2}
    {f : Fin P.n → Ord} (hf : IsLeast {g | Cov rows P g} f) :
    f = minimumMap rows P := by
  funext i
  apply le_antisymm
  · obtain ⟨g, hg, hgi⟩ := leastVal_attained i ⟨f, hf.1⟩
    exact (hf.2 hg i).trans_eq hgi
  · exact minimumMap_le hf.1 i

/-- Joint realization of coordinate minima is exactly pointwise leastness. -/
theorem exists_isLeast_iff_minimum_cov {rows : Rows} {P : Pat2} :
    (∃ f, IsLeast {g | Cov rows P g} f) ↔
      Cov rows P (minimumMap rows P) := by
  constructor
  · rintro ⟨f, hf⟩
    rw [← isLeast_eq_minimumMap hf]
    exact hf.1
  · intro h
    exact ⟨_, minimumMap_isLeast_of_cov h⟩

theorem minimumMap_append_old {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ f, Cov rows P f) (i : Fin P.n) :
    minimumMap rows (appendIsolated P) i.castSucc = minimumMap rows P i :=
  leastVal_append_old d hd hne i

theorem minimumMap_append_top {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f) :
    minimumMap rows (appendIsolated P) (Fin.last P.n) =
      minimumMap rows P d + 1 :=
  leastVal_append_top d hd hne

/-- The entire minimum vector, including the new successor coordinate. -/
theorem minimumMap_append_eq {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f) :
    minimumMap rows (appendIsolated P) =
      appendMap (minimumMap rows P) (minimumMap rows P d + 1) := by
  funext i
  by_cases hi : i.val < P.n
  · have he : i = (⟨i.val, hi⟩ : Fin P.n).castSucc := Fin.ext rfl
    rw [he, minimumMap_append_old d hd hne, appendMap_castSucc]
  · have he : i = Fin.last P.n := Fin.ext (by
      change i.val = P.n
      have hlt : i.val < P.n + 1 := i.isLt
      omega)
    rw [he, minimumMap_append_top d hd hne, appendMap_last]

/-- An isolated successor preserves and reflects joint coordinate attainment. -/
theorem minimumMap_append_cov_iff {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    Cov rows (appendIsolated P) (minimumMap rows (appendIsolated P)) ↔
      Cov rows P (minimumMap rows P) := by
  constructor
  · intro h
    have hold := Cov.comp (appendIsolated_pcov P) h
    have he : minimumMap rows (appendIsolated P) ∘ Fin.castSucc =
        minimumMap rows P := by
      funext i
      exact minimumMap_append_old d hd ⟨_, hold⟩ i
    rwa [he] at hold
  · intro h
    rw [minimumMap_append_eq d hd ⟨_, h⟩]
    exact cov_appendMap_succ d hd h

/-- Pointwise least-cover existence is unchanged by an isolated successor. -/
theorem exists_isLeast_append_iff {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    (∃ f, IsLeast {g | Cov rows (appendIsolated P) g} f) ↔
      ∃ f, IsLeast {g | Cov rows P g} f := by
  rw [exists_isLeast_iff_minimum_cov, exists_isLeast_iff_minimum_cov]
  exact minimumMap_append_cov_iff d hd

/-- Add a finite sequence of greatest points without new positive edges. -/
def appendTail (P : Pat2) : ℕ → Pat2
  | 0 => P
  | n + 1 => appendIsolated (appendTail P n)

/-- Track the designated maximum through finite successor extensions. -/
def tailTop (P : Pat2) (d : Fin P.n) : (n : ℕ) → Fin (appendTail P n).n
  | 0 => d
  | n + 1 => Fin.last (appendTail P n).n

/-- Track an original coordinate through the same extensions. -/
def tailEmbed (P : Pat2) : (n : ℕ) → Fin P.n → Fin (appendTail P n).n
  | 0 => id
  | n + 1 => Fin.castSucc ∘ tailEmbed P n

theorem tailTop_greatest (P : Pat2) (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (n : ℕ) : ∀ i, i ≤ tailTop P d n := by
  cases n with
  | zero => exact hd
  | succ n => exact fun i => Fin.le_last i

theorem appendTail_has_cover {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ f, Cov rows P f) (n : ℕ) :
    ∃ f, Cov rows (appendTail P n) f := by
  induction n with
  | zero => exact hne
  | succ n ih =>
    exact appendIsolated_has_cover (tailTop P d n) (tailTop_greatest P d hd n) ih

/-- Every original coordinate keeps its minimum through a finite free tail. -/
theorem minimumMap_tail_old {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ f, Cov rows P f) (n : ℕ) (i : Fin P.n) :
    minimumMap rows (appendTail P n) (tailEmbed P n i) =
      minimumMap rows P i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change minimumMap rows (appendIsolated (appendTail P n))
      (tailEmbed P n i).castSucc = _
    rw [minimumMap_append_old (tailTop P d n) (tailTop_greatest P d hd n)
      (appendTail_has_cover d hd hne n)]
    exact ih

/-- The least maximum after n isolated successors is the original plus n. -/
theorem minimumMap_tail_top {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ f, Cov rows P f) (n : ℕ) :
    minimumMap rows (appendTail P n) (tailTop P d n) =
      minimumMap rows P d + (n : Ord) := by
  induction n with
  | zero => simp [appendTail, tailTop]
  | succ n ih =>
    change minimumMap rows (appendIsolated (appendTail P n))
      (Fin.last (appendTail P n).n) = _
    rw [minimumMap_append_top (tailTop P d n) (tailTop_greatest P d hd n)
      (appendTail_has_cover d hd hne n), ih]
    simp only [Nat.cast_succ, add_assoc]

/-- No finite isolated tail can create or destroy pointwise leastness. -/
theorem minimumMap_tail_cov_iff {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (n : ℕ) :
    Cov rows (appendTail P n) (minimumMap rows (appendTail P n)) ↔
      Cov rows P (minimumMap rows P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (minimumMap_append_cov_iff (tailTop P d n)
      (tailTop_greatest P d hd n)).trans ih

theorem exists_isLeast_tail_iff {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (n : ℕ) :
    (∃ f, IsLeast {g | Cov rows (appendTail P n) g} f) ↔
      ∃ f, IsLeast {g | Cov rows P g} f := by
  rw [exists_isLeast_iff_minimum_cov, exists_isLeast_iff_minimum_cov]
  exact minimumMap_tail_cov_iff d hd n

theorem tail_isLeast {rows : Rows} {P : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hmu : Cov rows P (minimumMap rows P)) (n : ℕ) :
    IsLeast {g | Cov rows (appendTail P n) g}
      (minimumMap rows (appendTail P n)) :=
  minimumMap_isLeast_of_cov ((minimumMap_tail_cov_iff d hd n).2 hmu)

/-- In particular every canonical wrapper admits an arbitrary finite free tail. -/
theorem wrapped_tail_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (m n : ℕ) :
    IsLeast {g | Cov rows (appendTail (pairWithRoots m) n) g}
      (minimumMap rows (appendTail (pairWithRoots m) n)) :=
  tail_isLeast (pairTop m) (fun i => Fin.le_last i)
    (wrapped_isLeast_positive hR h1 h2 hne m).1 n

/-- Their least maxima form the successor sequence above the symbolic first top. -/
theorem wrapped_tail_top
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (m n : ℕ) :
    minimumMap rows (appendTail (pairWithRoots m) n)
      (tailTop (pairWithRoots m) (pairTop m) n) = firstTarget rows + (n : Ord) := by
  rw [minimumMap_tail_top (pairTop m) (fun i => Fin.le_last i)
    ⟨_, (wrapped_isLeast_positive hR h1 h2 hne m).1⟩]
  rw [wrapped_minimum_top_of_firstPair hR h1 h2 (firstPair_minima hR h1 h2 hne)]

end LogicUnity.CrossRepo.RnSuccessorMinima

#print axioms LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_append_cov_iff
#print axioms LogicUnity.CrossRepo.RnSuccessorMinima.exists_isLeast_tail_iff
#print axioms LogicUnity.CrossRepo.RnSuccessorMinima.wrapped_tail_isLeast
#print axioms LogicUnity.CrossRepo.RnSuccessorMinima.wrapped_tail_top
