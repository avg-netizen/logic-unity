-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PointedPatternComparison; 57 of 112 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.AmalgamationUniqueness
import Alexander313.Carlson.ExactLeastCopyAgreement

/-! # PointedPatternComparison

9 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str:
`Alexander313.Carlson.PointedPattern`, `Alexander313.Carlson.PointedPattern.iota`,
`Alexander313.Carlson.PointedPattern.lt_coreBound`, `Amalgamation.pointed_eq_iff`,
`Amalgamation.pointed_le_iff`, `Amalgamation.pointed_lt_iff`, `Amalgamation.pointed_one_iff`,
`Amalgamation.pointed_two_iff`.
-/

noncomputable section

namespace Alexander313.Carlson

/-- A finitely presented pattern with one distinguished carrier point. -/
structure PointedPattern where
  seed : CoreSeed
  point : ℚ
  mem : point ∈ seed.val.U

namespace PointedPattern

/-- Carlson's pointed-pattern map into the actual ordinal core. -/
def iota (p : PointedPattern) : Ordinal.{0} :=
  (coreRealization p.seed).label p.point

theorem lt_coreBound (p : PointedPattern) : p.iota < coreBound :=
  core_label_lt p.seed p.mem

end PointedPattern

namespace Str

variable {n : ℕ} {p : Fin n → PointedPattern} {Q : Str ℚ}

variable {f : Fin n → ℚ → ℚ}

private theorem Amalgamation.pointed_label
    (d : Amalgamation (fun i => (p i).seed.val.toStr) Q f)
    (B : PatternRealization Q) (i : Fin n) :
    B.label (f i (p i).point) = (p i).iota :=
  (d.embeddings i).exact_least_copy_agrees
    (hxExact := d.exact i) (A := coreRealization (p i).seed) (B := B)
    (p i).point (p i).mem

/-- Equality of core labels is exactly equality of the distinguished
points' images in any finite rational amalgamation. -/
theorem Amalgamation.pointed_eq_iff
    (d : Amalgamation (fun i => (p i).seed.val.toStr) Q f) (i j : Fin n) :
    (p i).iota = (p j).iota ↔ f i (p i).point = f j (p j).point := by
  let B := PatternRealization.ofPattern Q d.pattern
  rw [← d.pointed_label B i, ← d.pointed_label B j]
  exact ⟨B.seed_isIso.injOn (d.mem i (p i).mem) (d.mem j (p j).mem),
    congrArg B.label⟩

/-- The core order is the finite amalgamation order on these images. -/
theorem Amalgamation.pointed_le_iff
    (d : Amalgamation (fun i => (p i).seed.val.toStr) Q f) (i j : Fin n) :
    (p i).iota ≤ (p j).iota ↔ f i (p i).point ≤ f j (p j).point := by
  let B := PatternRealization.ofPattern Q d.pattern
  rw [← d.pointed_label B i, ← d.pointed_label B j]
  exact B.seed_isIso.le_iff (d.mem i (p i).mem) (d.mem j (p j).mem)

/-- The corresponding strict order comparison, derived from the same
finite isomorphism rather than an independent comparison assumption. -/
theorem Amalgamation.pointed_lt_iff
    (d : Amalgamation (fun i => (p i).seed.val.toStr) Q f) (i j : Fin n) :
    (p i).iota < (p j).iota ↔ f i (p i).point < f j (p j).point := by
  let B := PatternRealization.ofPattern Q d.pattern
  rw [← d.pointed_label B i, ← d.pointed_label B j]
  exact B.seed_isIso.lt_iff (d.mem i (p i).mem) (d.mem j (p j).mem)

/-- The actual ordinal R1 relation is read from either distinguished
image pair in any rational amalgamation. -/
theorem Amalgamation.pointed_one_iff
    (d : Amalgamation (fun i => (p i).seed.val.toStr) Q f) (i j : Fin n) :
    R1 (p i).iota (p j).iota ↔ Q.r₁ (f i (p i).point) (f j (p j).point) := by
  let B := PatternRealization.ofPattern Q d.pattern
  rw [← d.pointed_label B i, ← d.pointed_label B j]
  exact (B.seed_isIso.2.2 _ (d.mem i (p i).mem) _ (d.mem j (p j).mem)).1.symm

/-- The actual ordinal R2 relation is read from the same finite
amalgamation, including negative instances. -/
theorem Amalgamation.pointed_two_iff
    (d : Amalgamation (fun i => (p i).seed.val.toStr) Q f) (i j : Fin n) :
    R2 (p i).iota (p j).iota ↔ Q.r₂ (f i (p i).point) (f j (p j).point) := by
  let B := PatternRealization.ofPattern Q d.pattern
  rw [← d.pointed_label B i, ← d.pointed_label B j]
  exact (B.seed_isIso.2.2 _ (d.mem i (p i).mem) _ (d.mem j (p j).mem)).2.symm

end Str

end Alexander313.Carlson

end
