-- Origin: alexander-open-problems-results, module Alexander313.Carlson.Tallness; 62 of 119 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.ClosureSemantics
import Alexander313.Carlson.Patterns

/-! # Tallness

12 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson:
`every_pattern_covered`.
-/

noncomputable section

namespace Alexander313.Carlson

open Ordinal Cardinal

def nextReflectionPoint (a : Ordinal.{0}) (ha : a < ω₁) : Ordinal.{0} :=
  Classical.choose (exists_reflectionPoint_above ha)

theorem nextReflectionPoint_spec (a : Ordinal.{0}) (ha : a < ω₁) :
    a < nextReflectionPoint a ha ∧ ReflectionPoint (nextReflectionPoint a ha) :=
  Classical.choose_spec (exists_reflectionPoint_above ha)

abbrev ReflectionOrdinal := {a : Ordinal.{0} // ReflectionPoint a}

def firstReflectionOrdinal : ReflectionOrdinal :=
  ⟨nextReflectionPoint 0 (Cardinal.isSuccLimit_omega 1).pos,
    (nextReflectionPoint_spec 0 (Cardinal.isSuccLimit_omega 1).pos).2⟩

def advanceReflectionOrdinal (a : ReflectionOrdinal) : ReflectionOrdinal :=
  ⟨nextReflectionPoint a a.2.below, (nextReflectionPoint_spec a a.2.below).2⟩

theorem lt_advanceReflectionOrdinal (a : ReflectionOrdinal) :
    a.1 < (advanceReflectionOrdinal a).1 :=
  (nextReflectionPoint_spec a a.2.below).1

/-- A classical sequence of genuinely second-related countable ordinals. -/
def reflectionSequence (n : ℕ) : Ordinal.{0} :=
  (advanceReflectionOrdinal^[n] firstReflectionOrdinal).1

theorem reflectionSequence_point (n : ℕ) : ReflectionPoint (reflectionSequence n) :=
  (advanceReflectionOrdinal^[n] firstReflectionOrdinal).2

theorem reflectionSequence_strictMono : StrictMono reflectionSequence := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (advanceReflectionOrdinal^[n] firstReflectionOrdinal).1 <
    (advanceReflectionOrdinal^[n + 1] firstReflectionOrdinal).1
  rw [Function.iterate_succ_apply']
  exact lt_advanceReflectionOrdinal (advanceReflectionOrdinal^[n] firstReflectionOrdinal)

theorem reflectionSequence_second {i j : ℕ} (hij : i ≤ j) :
    R2 (reflectionSequence i) (reflectionSequence j) :=
  (reflectionSequence_point i).second (reflectionSequence_point j)
    (reflectionSequence_strictMono.monotone hij)

/-- Every finite pure pattern has a covering whose labels are countable
ordinals. The map need only carry relations forward, as Carlson requires. -/
theorem exists_covering_below_omega_one {α : Type*} [LinearOrder α]
    (P : Str α) (hP : P.IsPattern) :
    ∃ h : α → Ordinal.{0}, P.CoveringR h ∧ ∀ x ∈ P.U, h x < ω₁ := by
  classical
  let index (x : α) (hx : x ∈ P.U) := (P.U.orderIsoOfFin rfl).symm ⟨x, hx⟩
  let h (x : α) := if hx : x ∈ P.U then reflectionSequence (index x hx).val
    else reflectionSequence 0
  have hh (x : α) (hx : x ∈ P.U) : h x = reflectionSequence (index x hx).val := by
    simp only [h, hx, ↓reduceDIte]
  have hindex {x y : α} (hx : x ∈ P.U) (hy : y ∈ P.U) (hxy : x ≤ y) :
      index x hx ≤ index y hy := (P.U.orderIsoOfFin rfl).symm.monotone hxy
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    rw [hh x hx, hh y hy]
    exact reflectionSequence_strictMono ((P.U.orderIsoOfFin rfl).symm.strictMono hxy)
  · intro x hx y hy hxy
    rw [hh x hx, hh y hy]
    exact R2_R1 (reflectionSequence_second (hindex hx hy (hP.le₁ x hx y hy hxy)))
  · intro x hx y hy hxy
    rw [hh x hx, hh y hy]
    exact reflectionSequence_second
      (hindex hx hy (hP.le₁ x hx y hy (hP.sub₂ x hx y hy hxy)))
  · intro x hx
    rw [hh x hx]
    exact (reflectionSequence_point _).below

/-- Carlson Lemma 15.11, for the pure language `{≤, ≤₁, ≤₂}`. -/
theorem every_pattern_covered {α : Type*} [LinearOrder α] (P : Str α)
    (hP : P.IsPattern) : P.Covered := by
  obtain ⟨h, hh, _⟩ := exists_covering_below_omega_one P hP
  exact ⟨h, hh⟩

end Alexander313.Carlson

end
