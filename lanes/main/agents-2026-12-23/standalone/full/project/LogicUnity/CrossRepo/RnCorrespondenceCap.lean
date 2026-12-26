-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCorrespondenceCap; 57 of 158 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnCorrespondenceCap

10 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCorrespondenceCap:
`pairMatrix`, `pairMatrix_inScope`, `sigma_pair_iff`, `PairTargetsAbove`, `root_above_pair`, `Pat2`, `Cov`,
`PCov`, `leastVal`.
-/

namespace LogicUnity.CrossRepo.RnCorrespondenceCap

open OriginalProblems.Patterns Ordinal

/-- The prenex Σ₁ sentence `∃ x y, x <₂ y ∧ x < y` as a `Matrix` under one block of two
existential variables (the block is read as `∃ ¬ (matrix)`, hence the outer `neg`). -/
def pairMatrix : Matrix := .neg (.conj (.row 2 0 1) (.neg (.le 1 0)))

theorem pairMatrix_inScope : pairMatrix.inScope ([2].sum + 0) := by
  simp [pairMatrix, Matrix.inScope]

theorem sigma_pair_iff (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (h2 : allowed 2)
    (bound : Ord) (v : ℕ → Ord) :
    sigma rows allowed additive bound pairMatrix [2] v ↔
      ∃ p q, p < bound ∧ q < bound ∧ p < q ∧ rows 2 p q := by
  constructor
  · rintro ⟨w, hw, hn⟩
    simp only [sigma, pairMatrix, Matrix.eval, not_not, not_le] at hn
    refine ⟨w ⟨0, by decide⟩, w ⟨1, by decide⟩, hw _, hw _, ?_, ?_⟩
    · simpa using hn.2
    · simpa using hn.1.2
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    refine ⟨fun i => if i.1 = 0 then p else q, fun i => ?_, ?_⟩
    · by_cases hi : i.1 = 0 <;> simp [hi, hp, hq]
    · simp only [sigma, pairMatrix, Matrix.eval, not_not, not_le]
      exact ⟨⟨h2, by simpa using h⟩, by simpa using hpq⟩

/-- **Σ₁ pair cap.** If `a ≤₁ b` and a `<₂`-pair lies below `b`, a `<₂`-pair lies below `a`. -/
theorem pair_cap {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {a b p q : Ord} (hab : rows 1 a b) (hpq : p < q) (hqb : q < b) (h : rows 2 p q) :
    ∃ p' q', p' < q' ∧ q' < a ∧ rows 2 p' q' := by
  have key := ((hR.2 1 one_pos h1 a b).1 hab).2 [2] (by simp) 0 pairMatrix
    pairMatrix_inScope (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hb : sigma rows allowed additive b pairMatrix [2] (fun _ => 0) :=
    (sigma_pair_iff rows allowed additive h2 b _).2 ⟨p, q, hpq.trans hqb, hqb, hpq, h⟩
  obtain ⟨p', q', _, hq', hpq', h'⟩ := (sigma_pair_iff rows allowed additive h2 a _).1 (key.2 hb)
  exact ⟨p', q', hpq', hq', h'⟩

/-- Literature input, as a hypothesis: every `<₂`-pair has target at least `T`.
For pure `R₂`, Wilken (2012, Example after Thm 7.4; 2021, §3) gives the pointwise least pair
`ε₀·ω <₂ ε₀·(ω+1)`, i.e. `T = ε₀·(ω+1)`. -/
def PairTargetsAbove (rows : Rows) (T : Ord) : Prop :=
  ∀ p q, p < q → rows 2 p q → T ≤ q

/-- **Re-rooting law.** A point `r` with `r ≤₁ v` and a `<₂`-pair below `v` lies strictly
above the least pair target. -/
theorem root_above_pair {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2) {T : Ord}
    (hT : PairTargetsAbove rows T) {r v z w : Ord} (hrv : rows 1 r v) (hzw : z < w)
    (hwv : w < v) (h : rows 2 z w) : T < r := by
  obtain ⟨p', q', hpq, hq, h'⟩ := pair_cap hR h1 h2 hrv hzw hwv h
  exact (hT p' q' hpq h').trans_lt hq

/-- A finite order-2 pattern on `n` points: relations `1` and `2` as positive diagram. -/
structure Pat2 where
  n : ℕ
  rel : ℕ → Fin n → Fin n → Prop

/-- `f` covers `P` in `rows`: strictly increasing, relations 1 and 2 kept. -/
def Cov (rows : Rows) (P : Pat2) (f : Fin P.n → Ord) : Prop :=
  StrictMono f ∧ ∀ k, (k = 1 ∨ k = 2) → ∀ i j, P.rel k i j → rows k (f i) (f j)

/-- A covering of patterns: strictly increasing, relations 1 and 2 kept. -/
def PCov (P Q : Pat2) (h : Fin P.n → Fin Q.n) : Prop :=
  StrictMono h ∧ ∀ k, (k = 1 ∨ k = 2) → ∀ i j, P.rel k i j → Q.rel k (h i) (h j)

/-- Least value of a designated point over all covers. -/
noncomputable def leastVal (rows : Rows) (P : Pat2) (d : Fin P.n) : Ord :=
  sInf {x | ∃ f, Cov rows P f ∧ f d = x}

end LogicUnity.CrossRepo.RnCorrespondenceCap
