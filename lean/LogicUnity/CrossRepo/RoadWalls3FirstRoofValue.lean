import LogicUnity.CrossRepo.RoadWalls3FirstRoof
import LogicUnity.CrossRepo.RoadWalls3EpsLaw

/-! The first new wall of order 3. Names as in `RoadWalls3FirstRoof`: `T` the least target of a proper third-row pair,
`L = epsilonRoot T`, `H = lhB _ (coreBoundN 3) boostLimit` the first hard wall at or above `L`, `nest` the pattern
`x < a < t < y`, `x ≤₂ y`, `a ≤₃ t`.
* `first_roof_value`: `H = L * ω + L`, and this is the value of `nest`. So `H` is no counterexample.
* `no_wall_between`: no hard wall lies strictly between `L * ω` and that value.
* `next_missing_three`: a least counterexample of order 3 has an index above `boostLimit` that is a limit of epsilon numbers.
* `converse_three_iff_limit`: the converse of order 3 need only be shown for such indices. -/
namespace LogicUnity.CrossRepo.RoadWalls3FirstRoofValue
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open DotWallsPositiveCode (posMinSet_eq_canonicalRange)
open RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open Walls3Complete3pt4ptElimination
open DotWalls3Transfinite RoadWalls3FirstRoof RoadWalls3EpsLaw
open scoped Ordinal

abbrev O := Ordinal.{0}
abbrev R3 : Rows := canon (· ≤ 3) false
theorem hR3 : presents (· ≤ 3) false R3 := presents_canon _ _

variable {T z : O}

theorem frontier_isLh (first : RowTargetsAbove R3 3 T) (zt : z < T) (edge : R3 3 z T) :
    IsLh (R3 1) (epsilonRoot T) (lhB R3 (coreBoundN 3) boostLimit) := by
  have spec := (kappaB_spec hR3 (by decide) (boost_frontier_in_domain hR3 first zt edge)).2
  rwa [boost_frontier_kappa_unconditional hR3 first zt edge] at spec

theorem frontier_base (first : RowTargetsAbove R3 3 T) (zt : z < T) (edge : R3 3 z T) : Base R3 3 (epsilonRoot T) := by
  have lh := frontier_isLh first zt edge
  have lim := boost_frontier_limitWalls hR3 first zt edge
  have gt := first_roof_gt hR3 first zt edge
  have HB := lhB_lt_B (boost_frontier_in_domain hR3 first zt edge)
  refine ⟨hR3, by decide, boost_frontier_min1 hR3 first zt edge, lim.1, fun x hx => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨W, a, b, c⟩ := lim.2 x hx
    refine ⟨W, ?_, a, b⟩
    by_contra no
    -- a least counterexample at or below `W` would have an index from `boostLimit` on
    have WB : W < coreBoundN 3 := (b.trans (frontier_lt hR3 first zt edge)).trans (gt.trans HB)
    let Z : Set O := {H | HardWall R3 H ∧ H ∉ PosMinSet R3 3}
    have hm : sInf Z ∈ Z := csInf_mem ⟨W, c, no⟩
    have le : sInf Z ≤ W := csInf_le' ⟨c, no⟩
    have hmin : IsLeastNonPosWall R3 3 (sInf Z) := ⟨hm.1, hm.2, fun H hH hw => by
      by_contra h; exact notMem_of_lt_csInf' hH ⟨hw, h⟩⟩
    obtain ⟨i, hi, e, Ci, eps⟩ := least_missing_R3_index_strictly_above_R2 first zt edge (le.trans_lt WB) hmin
    have ge := boostLimit_le_every_larger_epsilon Ci eps
    have : lhB R3 (coreBoundN 3) boostLimit ≤ lhB R3 (coreBoundN 3) i := by
      rcases ge.lt_or_eq with l | l
      · exact (lhB_strictMono l hi).le
      · rw [l]
    rw [e] at this
    exact (this.trans le).not_gt (b.trans ((frontier_lt hR3 first zt edge).trans gt))
  · refine (rowsN_laws1 hR3 (by decide)).between lh.1 le_self_add (le_trans ?_ gt.le)
    calc epsilonRoot T + ρ ≤ epsilonRoot T * ((2 : ℕ) : O) := by rw [mul_succ_left]; simpa using hρ.le
      _ ≤ _ := ((mul_lt_mul_iff_right₀ lim.1).2 (Ordinal.natCast_lt_omega0 2)).le

/-- **The first new wall of order 3 is `L * ω + L`, the value of the pattern `nest`.** -/
theorem first_roof_value (first : RowTargetsAbove R3 3 T) (zt : z < T) (edge : R3 3 z T) :
    lhB R3 (coreBoundN 3) boostLimit = epsilonRoot T * ω + epsilonRoot T ∧
      canonicalValue 3 nest = epsilonRoot T * ω + epsilonRoot T := by
  have B := frontier_base first zt edge
  have low := (frontier_isLh first zt edge).2 B.rowOne_top
  have up : canonicalValue 3 nest ≤ epsilonRoot T * ω + epsilonRoot T := by
    have z0 : 0 < z := (strict_row_source_isLimit hR3 (j := 3) (by decide) le_rfl zt edge).bot_lt
    have TL : T < epsilonRoot T := by
      have := (Ordinal.isNormal_mul_right (zero_le.trans_lt zt)).strictMono
        (show (1 : O) < boostLimit from by simpa using boostLimit_isSuccLimit.succ_lt boostLimit_isSuccLimit.bot_lt)
      simpa [epsilonRoot] using this
    set M := epsilonRoot T * ω
    let f : Fin 4 → O := ![M, M + z, M + T, M + epsilonRoot T]
    have fm : StrictMono f := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      · exact lt_add_of_pos_right M z0
      · exact (add_lt_add_iff_left M).2 zt
      · exact (add_lt_add_iff_left M).2 TL
    have e3 : R3 3 (M + z) (M + T) := (B.shift_top z0 zt.le TL.le (by decide) le_rfl).2 edge
    have e2 : R3 2 M (M + epsilonRoot T) := B.rowTwo_top
    have r : ∀ k ≤ 3, ∀ i j : Fin 4, nestRel k i j = true → R3 k (f i) (f j) := by
      intro k k3 i j h
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · rw [hR3.1]
        refine fm.monotone ?_
        simp only [nestRel, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      by_cases ij : i = j
      · subst ij; exact rowsN_refl hR3 k3 _
      · have down : ∀ {x y : O}, R3 2 x y → k ≤ 2 → R3 k x y := fun h l => rowsN_mono hR3 k0 l (by decide) h
        have m1 : R3 1 M (M + epsilonRoot T) := rowsN_mono hR3 le_rfl (by decide) (by decide) e2
        have l1 := rowsN_laws1 hR3 (by decide)
        have d3 : R3 k (M + z) (M + T) := rowsN_mono hR3 k0 k3 le_rfl e3
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | skip
        all_goals simp [nestRel, k0.ne'] at h
        · subst h; exact l1.between m1 le_self_add ((add_le_add_iff_left M).2 (zt.trans TL).le)
        · subst h; exact l1.between m1 le_self_add ((add_le_add_iff_left M).2 TL.le)
        · exact down e2 (by omega)
        · exact d3
    have s := nest_size
    let p : Fin (size nest) → Fin 4 := fun i => ⟨i, by omega⟩
    refine (canonicalValue_spec nest_pattern).2 ⟨fun i => f (p i), ⟨fun i j ij => fm ij, fun k k3 i j h => ?_⟩, ?_⟩
    · have := r k k3 (p i) (p j) ((nest_rel k3 (p i).2 (p j).2).1 h)
      have bd : f (p j) ≤ coreBoundN 3 := (fm.monotone (Fin.le_last (p j))).trans
        (low.trans (lhB_lt_B (boost_frontier_in_domain hR3 first zt edge)).le)
      exact (all_row_coreAgreement_N hR3 (by decide : 1 ≤ 3) (fun _ _ h => h) _ bd k k3 _).2.1 this
    · refine ⟨⟨⟨3, by omega⟩, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact fm.monotone (Fin.le_last (p i))
  have mid := first_roof_le_nested hR3 first zt edge
  exact ⟨(mid.trans up).antisymm low, up.antisymm (low.trans mid)⟩

theorem first_roof_canonical (first : RowTargetsAbove R3 3 T) (zt : z < T) (edge : R3 3 z T) :
    lhB R3 (coreBoundN 3) boostLimit ∈ canonicalRange 3 := by
  obtain ⟨a, b⟩ := first_roof_value first zt edge
  exact ⟨nest, nest_pattern, by rw [a, b]⟩

/-- No hard wall lies strictly between `L * ω` and the value of `nest`. -/
theorem no_wall_between (first : RowTargetsAbove R3 3 T) (zt : z < T) (edge : R3 3 z T) :
    ∀ y, epsilonRoot T * ω < y → y < canonicalValue 3 nest → ¬ HardWall R3 y := by
  intro y hy yv hw
  obtain ⟨a, b⟩ := first_roof_value first zt edge
  exact hw _ ((frontier_lt hR3 first zt edge).le.trans hy.le) _ (yv.trans_eq (b.trans a.symm)) (frontier_isLh first zt edge).1

/-- A least counterexample of order 3 has an index above `boostLimit` that is a limit of epsilon numbers. -/
theorem next_missing_three {H₀ : O} (hB : H₀ < coreBoundN 3) (hmin : IsLeastNonPosWall R3 3 H₀) :
    ∃ i < thetaB R3 (coreBoundN 3), lhB R3 (coreBoundN 3) i = H₀ ∧ boostLimit < i ∧
      ∀ b < i, ∃ j, b < j ∧ j < i ∧ ω ^ j = j := by
  obtain ⟨T, a, first, aT, edge⟩ := exists_first_row3_pair_of_leastNonPosWall hR3 hmin
  obtain ⟨i, hi, e, Ei, _⟩ := next_missing first aT edge (first_roof_canonical first aT edge) hB hmin
  obtain ⟨i', hi', e', _, lim⟩ := least_missing_index_limit_of_epsilons (by decide) hB hmin
  have : i = i' := lhB_injective_of_lt hi hi' (e.trans e'.symm)
  subst this
  exact ⟨i, hi, e, Ei, lim⟩

/-- The converse of order 3 need only be shown for walls whose index is a limit of epsilon numbers above `boostLimit`. -/
theorem converse_three_iff_limit :
    HardWallConverseN 3 ↔ ∀ i < thetaB R3 (coreBoundN 3), boostLimit < i → (∀ b < i, ∃ j, b < j ∧ j < i ∧ ω ^ j = j) →
      lhB R3 (coreBoundN 3) i ∈ canonicalRange 3 := by
  constructor
  · intro h i hi _ _
    exact h _ (lhB_mem hi).1 (lhB_wall hi)
  · intro h
    by_contra hno
    obtain ⟨H₀, hB, hmin⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by decide) hno
    obtain ⟨i, hi, e, Ei, lim⟩ := next_missing_three hB hmin
    apply hmin.2.1
    rw [posMinSet_eq_canonicalRange (by decide) hR3, ← e]
    exact h i hi Ei lim

#print axioms first_roof_value
#print axioms no_wall_between
#print axioms next_missing_three
#print axioms converse_three_iff_limit
end LogicUnity.CrossRepo.RoadWalls3FirstRoofValue
