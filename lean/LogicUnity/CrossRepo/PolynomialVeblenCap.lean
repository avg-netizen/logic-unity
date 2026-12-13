import Proofs.Dec8.IV6ShiftedBoundaryIndex

/-! One cap interface for the executable finite-window supplier.
The finite-level coefficient shift and the top polynomial
one-site shift are different, and both must be retained. -/
namespace LogicUnity.CrossRepo.PolynomialVeblenCap

open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}

noncomputable def multiplier (k : O) : O := if k<ω then k+1 else k

noncomputable def finalSite (k : O) : O := if k=polyBoundary then 1 else 0

noncomputable def capValue (k i : O) : O :=
  veblen k i*multiplier k+finalSite k+(if i=0 then 0 else trailingPower i)

/-- Reuses the global finite-multiple, polynomial scale,
and shifted-boundary theorems. No separate mathematical
necessity claim is made for the omega subcase. -/
theorem exact_cap {R : Rows} (hR : presents (·≤1) true R)
    {k i : O} (positive : 0<k) (upper : k≤polyBoundary) (index : i<veblen k i) :
    RowOneExactCap R (veblen k i) (capValue k i) := by
  have top : (ω:O)<polyBoundary := by
    calc
      (ω:O) = (ω:O)^(1:O) := (opow_one _).symm
      _ < (ω:O)^ω := (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  by_cases small : k<ω
  · obtain ⟨n,rfl⟩ := lt_omega0.mp small
    cases n with
    | zero => exact (not_lt_zero (by simpa only [Nat.cast_zero] using positive)).elim
    | succ n =>
      have idx : i<finiteReachEnum n i := by
        rw [finiteReachEnum_eq_veblen,←Nat.cast_succ]
        exact index
      have res := finiteReach_exact_cap_of_index_lt hR n i idx
      rw [finiteReachEnum_eq_veblen,←Nat.cast_succ] at res
      simpa only [capValue,multiplier,if_pos small,finalSite,if_neg (small.trans top).ne,
        add_zero,←Nat.cast_succ] using res
  by_cases last : k=polyBoundary
  · subst k
    simpa only [capValue,multiplier,if_neg small,finalSite,if_pos rfl,if_true,←Order.succ_eq_add_one] using
      boundary_exact_cap_of_index_lt hR i index
  have w := le_of_not_gt small
  have less := upper.lt_of_ne last
  obtain ⟨s,t,scale,terms⟩ := polynomial_multiplier_plan k positive less
  have cls : Set.range (veblen k)=ScaleClass R s := by
    ext x
    constructor
    · intro h
      rcases h with ⟨j,rfl⟩
      exact ⟨veblen_pos, (scale _).symm ▸
        (rowOne_polynomial_iff_veblen hR k w upper veblen_pos).mpr ⟨j,rfl⟩⟩
    · rintro ⟨xp,edge⟩
      exact (rowOne_polynomial_iff_veblen hR k w upper xp).mp (scale _ ▸ edge)
  have res := scale_exact_cap_of_index_lt hR s terms (isNormal_veblen k) cls
    (epsilon_of_veblen_index positive) i index
  simpa only [capValue,multiplier,if_neg small,finalSite,if_neg last,add_zero,scale] using res

theorem exact_row {R : Rows} (hR : presents (·≤1) true R)
    {k i : O} (positive : 0<k) (upper : k≤polyBoundary) (index : i<veblen k i) (y : O) :
    R 1 (veblen k i) y ↔ veblen k i≤y ∧ y≤capValue k i := by
  have bound := (exact_cap hR positive upper index).2
  exact ⟨fun h=>⟨presented_row_le hR le_rfl h,(bound _ (presented_row_le hR le_rfl h)).mp h⟩,
    fun ⟨lo,hi⟩=>(bound _ lo).mpr hi⟩

#print axioms exact_row
end LogicUnity.CrossRepo.PolynomialVeblenCap
