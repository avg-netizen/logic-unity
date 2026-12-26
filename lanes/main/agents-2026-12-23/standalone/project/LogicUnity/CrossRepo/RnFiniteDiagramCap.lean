-- Origin: logic-unity, module LogicUnity.CrossRepo.RnFiniteDiagramCap; 25 of 168 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Finite-diagram caps for every presenting R_n

A positive resemblance row reflects every finite signed quantifier-free diagram
in the available language, with parameters fixed below its source.  The pair cap
is one instance; arbitrary finite chains give a hierarchy of threshold caps.

No value for any threshold, and no correspondence with Qi ranks, is assumed or
deduced here.  In particular a witness at the target endpoint is not below it.
-/

namespace LogicUnity.CrossRepo.RnFiniteDiagramCap

open OriginalProblems.Patterns

/-- Prepend a finite tuple to the fixed parameter assignment. -/
def assign {m : ℕ} (w : Fin m → Ord) (v : ℕ → Ord) (i : ℕ) : Ord :=
  if h : i < m then w ⟨i, h⟩ else v (i - m)

/-- A finite tuple realizing a quantifier-free matrix inside a prefix. -/
def RealizedBelow (rows : Rows) (allowed : ℕ → Prop) (additive : Bool)
    (m : ℕ) (p : Matrix) (v : ℕ → Ord) (bound : Ord) : Prop :=
  ∃ w : Fin m → Ord, (∀ i, w i < bound) ∧ p.eval rows allowed additive (assign w v)

theorem sigma_exists_iff (rows : Rows) (allowed : ℕ → Prop) (additive : Bool)
    (m : ℕ) (p : Matrix) (v : ℕ → Ord) (bound : Ord) :
    sigma rows allowed additive bound (.neg p) [m] v ↔
      RealizedBelow rows allowed additive m p v bound := by
  classical
  simp only [sigma, Matrix.eval, not_not, RealizedBelow]
  rfl

/-- Signed finite diagrams reflect at every positive allowed row.  Relation labels
in the matrix may be any labels in the language, not only labels below k. -/
theorem finite_diagram_iff {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {k : ℕ} (hk : 0 < k) (hallowed : allowed k)
    {a b : Ord} (hab : rows k a b) (m n : ℕ) (p : Matrix)
    (hs : p.inScope (m + n)) (v : ℕ → Ord) (hv : ∀ i < n, v i < a) :
    RealizedBelow rows allowed additive m p v a ↔
      RealizedBelow rows allowed additive m p v b := by
  have h := ((hR.2 k hk hallowed a b).1 hab).2 [m] (by simp only [List.length_singleton]; omega)
    n (.neg p) (by simpa [Matrix.inScope] using hs) v hv
  simpa only [sigma_exists_iff] using h

end LogicUnity.CrossRepo.RnFiniteDiagramCap
