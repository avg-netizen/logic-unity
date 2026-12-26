-- Origin: logic-unity, module LogicUnity.CrossRepo.RnTopTargetMinima; 120 of 272 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnFiniteDiagramCap
import LogicUnity.CrossRepo.RnWrappingMinima
import Proofs.N61.FiniteReflection

/-! # RnTopTargetMinima

7 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnTopTargetMinima:
`cover_reflect_below`, `first_index_le`, `second_index_le`, `minimumMap_preserves_first`,
`minimumMap_first_cap`, `SecondTargetsTop`.
-/

namespace LogicUnity.CrossRepo.RnTopTargetMinima

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentSuccessor

open LogicUnity.CrossRepo.RnWrappingMinima

open LogicUnity.CrossRepo.RnFiniteDiagramCap

open Proofs.N61

/-- A positive finite cover wholly below a reflection target can be moved
wholly below its source. The finite signed atomic description of the given
tuple supplies the formula; only its order and row-one/two facts are needed. -/
theorem cover_reflect_below
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k)
    {a b : Ord} (hab : rows k a b) {P : Pat2} {g : Fin P.n → Ord}
    (hg : Cov rows P g) (hgb : ∀ i, g i < b) :
    ∃ f, Cov rows P f ∧ ∀ i, f i < a := by
  classical
  by_cases hn : 0 < P.n
  · let v : ℕ → Ord := fun _ => 0
    let w : ℕ → Ord := assign g v
    let D : Matrix := andMatrix ((atomList 2 P.n).map
      (signedLit rows allowed additive w))
    have hD : D.inScope (P.n + 0) := by
      simp only [Nat.add_zero]
      apply andMatrix_scope hn
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact signedLit_scope rows allowed additive w (atomList_scope hq)
    have hself : D.eval rows allowed additive (assign g v) := by
      dsimp [D]
      rw [andMatrix_eval]
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact (signedLit_eval rows allowed additive w w q).2 Iff.rfl
    obtain ⟨f, hfa, hDf⟩ :=
      (finite_diagram_iff hR hk hK hab P.n 0 D hD v
        (fun i hi => False.elim (Nat.not_lt_zero i hi))).2 ⟨g, hgb, hself⟩
    have hagree (p : Matrix) (hp : p ∈ atomList 2 P.n) :
        p.eval rows allowed additive (assign g v) ↔
          p.eval rows allowed additive (assign f v) := by
      have hmem : signedLit rows allowed additive w p ∈
          (atomList 2 P.n).map (signedLit rows allowed additive w) :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      exact (signedLit_eval rows allowed additive w (assign f v) p).1
        ((andMatrix_eval rows allowed additive (assign f v) _).1 hDf _ hmem)
    refine ⟨f, ⟨?_, ?_⟩, hfa⟩
    · intro i j hij
      have hh := (hagree (.le j.val i.val) (mem_atomList_le j.isLt i.isLt)).not
      have hgnot : ¬ (Matrix.le j.val i.val).eval rows allowed additive (assign g v) := by
        simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt]
          using (hg.1 hij).not_ge
      have hfnot := hh.1 hgnot
      simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt, not_le] using hfnot
    · intro r hr i j hij
      have hr2 : r ≤ 2 := by rcases hr with rfl | rfl <;> decide
      have hrA : allowed r := by rcases hr with rfl | rfl <;> assumption
      have hgrel : (.row r i.val j.val : OriginalProblems.Patterns.Matrix).eval rows allowed additive (assign g v) := by
        simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt] using
          And.intro hrA (hg.2 r hr i j hij)
      have hfrel := (hagree (.row r i.val j.val)
        (mem_atomList_row hr2 i.isLt j.isLt)).1 hgrel
      simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt, hrA, true_and]
        using hfrel
  · exact ⟨g, hg, fun i => False.elim (hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩

/-- Any required first-row edge in a coverable diagram is forward. -/
theorem first_index_le {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {i j : Fin P.n} (hij : P.rel 1 i j) :
    i ≤ j := by
  obtain ⟨f, hf⟩ := hne
  have hle := ((hR.2 1 Nat.one_pos h1 _ _).1 (hf.2 1 (Or.inl rfl) i j hij)).1
  exact le_of_not_gt (fun hji => (hf.1 hji).not_ge hle)

/-- Any required second-row edge in a coverable diagram is forward. -/
theorem second_index_le {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {i j : Fin P.n} (hij : P.rel 2 i j) :
    i ≤ j := by
  obtain ⟨f, hf⟩ := hne
  have hle := ((hR.2 2 (by decide) h2 _ _).1 (hf.2 2 (Or.inr rfl) i j hij)).1
  exact le_of_not_gt (fun hji => (hf.1 hji).not_ge hle)

/-- Coordinate minima preserve arbitrary positive first-row constraints.
This requires neither a greatest point nor any restriction on row two. -/
theorem minimumMap_preserves_first
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {i j : Fin P.n} (hij : P.rel 1 i j) :
    rows 1 (minimumMap rows P i) (minimumMap rows P j) := by
  obtain ⟨f, hf, hfi⟩ := leastVal_attained i hne
  have hreach : rows 1 (minimumMap rows P i) (f j) := by
    change rows 1 (leastVal rows P i) (f j)
    rw [← hfi]
    exact hf.2 1 (Or.inl rfl) i j hij
  exact rowOne_between hR h1
    ((minimumMap_strictMono hne).monotone (first_index_le hR h1 hne hij))
    (minimumMap_le hf j) hreach

/-- A diagram's own coordinate minimum cannot reach above its least maximum
by any positive admitted row. Otherwise a minimum-top cover would reflect
wholly below the coordinate minimum, contradicting its defining lower bound. -/
theorem minimumMap_row_cap
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (i : Fin P.n)
    {b : Ord} (hreach : rows k (minimumMap rows P i) b) :
    b ≤ minimumMap rows P d := by
  by_contra hnot
  have htop : minimumMap rows P d < b := lt_of_not_ge hnot
  obtain ⟨g, hg, hgd⟩ := leastVal_attained d hne
  have hgb : ∀ j, g j < b := fun j =>
    ((hg.1.monotone (hd j)).trans_eq hgd).trans_lt htop
  obtain ⟨f, hf, hfa⟩ := cover_reflect_below hR h1 h2 hk hK hreach hg hgb
  exact (hfa i).not_ge (minimumMap_le hf i)

/-- The first-row instance of the intrinsic coordinate cap. -/
theorem minimumMap_first_cap
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (i : Fin P.n)
    {b : Ord} (hreach : rows 1 (minimumMap rows P i) b) :
    b ≤ minimumMap rows P d :=
  minimumMap_row_cap hR h1 h2 Nat.one_pos h1 hne d hd i hreach

/-- Syntactic fragment: every required proper forward row-two edge ends at d.
Coverability separately excludes backward constraints. -/
def SecondTargetsTop (P : Pat2) (d : Fin P.n) : Prop :=
  ∀ i j, i < j → P.rel 2 i j → j = d

end LogicUnity.CrossRepo.RnTopTargetMinima
