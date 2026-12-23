import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatProg

/-! Audit 26, part B. -/

namespace LogicUnity.CrossRepo.MainMeasPat.Audit26
open LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainCoitPart Cardinal

universe u v
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

include r h in
/-- The list of minimal copies contains every tuple of names of the search space that names a minimal copy. -/
theorem all_names (D : Dat) {v w : List (Tm ℕ)} (hv : v ∈ minCopies D) (hw : w ∈ cand D.1)
    (e : pts r h D.1 w = pts r h D.1 v) : w ∈ minCopies D := by
  obtain ⟨-, k⟩ := List.mem_filter.mp hv
  obtain ⟨c, H⟩ := of_decide_eq_true k
  refine List.mem_filter.mpr ⟨hw, decide_eq_true ⟨(isCopy_iff r h D w).mpr (e ▸ (isCopy_iff r h D v).mp c), fun x hx k l => ?_⟩⟩
  rw [le_iff r h, e] at l ⊢
  exact (le_iff r h _ _).mp (H x hx k ((le_iff r h _ _).mpr l))

/-- ω and 1 + ω are two names of one point; both have terms and lengths that are allowed in the search space. -/
example : nrm [((none, [0]) : MainMeasCalc.Nm ℕ)] = nrm [((none, []) : MainMeasCalc.Nm ℕ), (none, [0])] := by decide

/-- `IsMin` is `Minimal`. -/
theorem isMin_iff {n : ℕ} {I : Type v} [LinearOrder I] (R : (Fin n → (plus r h).Iter I) → Prop) (x : Fin n → (plus r h).Iter I) :
    IsMin r h R x ↔ Minimal R x :=
  ⟨fun m => ⟨m.1, fun y hy l => (m.2 y hy l).ge⟩, fun m => ⟨m.prop, fun _ hy l => le_antisymm l (m.le_of_le hy l)⟩⟩

/-- The numbers 1 < x < y < z with no sum among them. Below: the minimal ones among numbers under 12. -/
def nosum (x : Fin 4 → ℕ) : Bool := decide (x 0 = 1 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 ∧ ∀ i j k, x i + x j ≠ x k)

#eval (List.range 12).flatMap fun a => (List.range 12).flatMap fun b => (List.range 12).filterMap fun c =>
  if nosum ![1, a, b, c] ∧ ¬ ((List.range (a+1)).any fun a' => (List.range (b+1)).any fun b' => (List.range (c+1)).any fun c' =>
    nosum ![1, a', b', c'] && decide ((a', b', c') ≠ (a, b, c))) then some (a, b, c) else none

#print axioms all_names
#print axioms isMin_iff

end LogicUnity.CrossRepo.MainMeasPat.Audit26
