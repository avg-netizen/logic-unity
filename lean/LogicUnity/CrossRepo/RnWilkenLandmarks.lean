import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon

/-!
# Wilken 2021 landmarks for pure order two, I: `lh(ε₀) = ε₀·(ω+1)`

Lane: claudep F3 (`lanes/claudep/F3-wilken-landmarks`).  Source of the target:
`tracks/A-reflection-algebra/notes/drafts/I1-WILKEN-LANDMARKS-draft.md` §1f (a derived value;
Wilken 2021 prints `lh(ε₀·(ω+1)) = ε₀·(ω+1)` on p. 2 but not `lh(ε₀)`).

For every `rows` with `presents (· ≤ 2) false rows`, writing `≤₁` for row one:

* `eps_min1`: `ε₀` is `≤₁`-minimal.
* `rows1_eps_iff`: `ε₀ ≤₁ y ↔ ε₀ ≤ y ∧ y ≤ ε₀·(ω+1)` (the `≤₁`-successors of `ε₀` are exactly
  the closed interval `[ε₀, ε₀·(ω+1)]`).
* **`eps_isLh`: `lh(ε₀) = ε₀·(ω+1)`.**
* `root_eps_mul`: the `≤₁`-root of `ε₀·(ω+1)` is `ε₀`.
* **`eps_isKappaIndex`: `ε₀` is the `ε₀`-th `≤₁`-minimal ordinal** (Wilken's `κ_{ε₀} = ε₀`).
* `not_hardWall_eps`, `eps_next_value`: `ε₀` is not a hard wall and `ε₀·(ω+1)` is the least
  canonical value above `ε₀`.
-/

namespace LogicUnity.CrossRepo.RnWilkenLandmarks

open OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnIndexCalibration
open scoped Ordinal

variable {rows : Rows}

/-- `ε₀ ≤₁ ε₀·ω + ε₀`: row one agrees with pure R₁ at targets `≤ P`, and `ε₀` reaches
everything in pure R₁. -/
theorem rows1_eps_P (hR : presents (· ≤ 2) false rows) : rows 1 ε₀ P :=
  (agree_P hR le_rfl).2 (RnFirstPairWitness.epsilon_reaches eps_lt_P.le)

/-- `ε₀` is `≤₁`-minimal. -/
theorem eps_min1 (hR : presents (· ≤ 2) false rows) : Min1 (rows 1) (ε₀ : Ord) :=
  fun _ hu h =>
    RnEpsilonLowerBound.no_pureR1_predecessor_epsilon hu ((agree_P hR eps_lt_P.le).1 h)

/-- `P = ε₀·ω + ε₀` is a hard wall of every presentation. -/
theorem hardWall_P (hR : presents (· ≤ 2) false rows) : HardWall rows P :=
  canonical_hardWall hR Pv

/-- `lh(ε₀) = P`. -/
theorem eps_isLh_P (hR : presents (· ≤ 2) false rows) : IsLh (rows 1) (ε₀ : Ord) P :=
  ⟨rows1_eps_P hR, fun y hy => not_lt.1 fun hlt => hardWall_P hR ε₀ eps_lt_P.le y hlt hy⟩

/-- **`lh(ε₀) = ε₀·(ω+1)`** in every pure order-two presentation. -/
theorem eps_isLh (hR : presents (· ≤ 2) false rows) :
    IsLh (rows 1) (ε₀ : Ord) (ε₀ * (ω + 1)) := by
  rw [← P_eq]; exact eps_isLh_P hR

/-- The `≤₁`-successors of `ε₀` are exactly the closed interval `[ε₀, ε₀·(ω+1)]`. -/
theorem rows1_eps_iff (hR : presents (· ≤ 2) false rows) (y : Ord) :
    rows 1 ε₀ y ↔ ε₀ ≤ y ∧ y ≤ ε₀ * (ω + 1) :=
  ⟨fun h => ⟨(laws hR).le h, (eps_isLh hR).2 h⟩,
    fun h => (laws hR).between (eps_isLh hR).1 h.1 h.2⟩

/-- The `≤₁`-root of `ε₀·(ω+1)` is `ε₀`. -/
theorem root_P (hR : presents (· ≤ 2) false rows) : root (rows 1) P = ε₀ :=
  root_eq_of_isLh (laws hR) (eps_min1 hR) (eps_isLh_P hR)

theorem root_eps_mul (hR : presents (· ≤ 2) false rows) :
    root (rows 1) ((ε₀ : Ord) * (ω + 1)) = ε₀ := by
  rw [← P_eq]; exact root_P hR

/-- **`κ_{ε₀} = ε₀`**: `ε₀` is the `ε₀`-th `≤₁`-minimal ordinal. -/
theorem eps_isKappaIndex (hR : presents (· ≤ 2) false rows) :
    IsKappaIndex (rows 1) (ε₀ : Ord) ε₀ := by
  have h := isKappaIndex_valueIndex hR Pv
  rw [valueIndex_P] at h
  have hr : root (rows 1) Pv.1 = ε₀ := root_P hR
  rwa [hr] at h

/-- `ε₀` is not a hard wall (it reaches `ε₀·(ω+1)`). -/
theorem not_hardWall_eps (hR : presents (· ≤ 2) false rows) : ¬ HardWall rows (ε₀ : Ord) :=
  fun h => h ε₀ le_rfl P eps_lt_P (rows1_eps_P hR)

/-- `ε₀·(ω+1)` is the least canonical value above `ε₀`. -/
theorem eps_next_value :
    IsLeast {w : Ord | w ∈ canonicalRange 2 ∧ (ε₀ : Ord) < w} ((ε₀ : Ord) * (ω + 1)) := by
  rw [← P_eq]
  exact ⟨⟨P_mem, eps_lt_P⟩, fun w hw => not_lt.1 fun hlt =>
    (lt_epsilon_of_mem hw.1 hlt).not_gt hw.2⟩

end LogicUnity.CrossRepo.RnWilkenLandmarks

#print axioms LogicUnity.CrossRepo.RnWilkenLandmarks.eps_min1
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarks.eps_isLh
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarks.rows1_eps_iff
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarks.root_eps_mul
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarks.eps_isKappaIndex
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarks.not_hardWall_eps
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarks.eps_next_value
