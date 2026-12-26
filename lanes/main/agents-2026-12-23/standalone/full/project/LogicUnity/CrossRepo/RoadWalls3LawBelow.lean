-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3LawBelow; 33 of 270 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.DotWalls3TransfiniteInitialValues
import LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
import LogicUnity.CrossRepo.HeightStopsSmallMuClosure
import LogicUnity.CrossRepo.RoadWalls3FirstRoof
import LogicUnity.CrossRepo.RoadWalls3LawBase

/-! # RoadWalls3LawBelow

7 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWalls3Law:
`kappa_fixed`, `gamma_below`, `closed_gamma`.
-/

namespace LogicUnity.CrossRepo.RoadWalls3Law

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence RoadWalls3EpsLaw

open DotWallsPositiveCode Walls3GlobalBoundBarrier DotWalls3EpsilonRoof

open RoadWalls3Levels RoadWalls3Values RoadWalls3FirstRoof

open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents exists_least_third_pair)

open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)

open LogicUnity.CrossRepo.RnKappaRecursion LogicUnity.CrossRepo.RnGeneralWallShiftKappa

open DotWalls3Transfinite (lhB_eq_lhValN_two_below_first first_target_index)

open scoped Ordinal

open Classical

local notation "R₃" => canon (· ≤ 3) false

local notation "C" => coreBoundN 3

local notation "w" => lhB R₃ C

local notation "k" => kappaB R₃ C

variable {ζ i β δ : O}

/-- A first pair with the third relation, inside the core. -/
theorem first_pair : ∃ T a, RowTargetsAbove R₃ 3 T ∧ a < T ∧ R₃ 3 a T ∧ T < C := by
  obtain ⟨f, cov, great⟩ := (canonicalValue_spec nest_pattern).1
  have s := nest_size
  let p : Fin 4 → Fin (size nest) := fun i => ⟨i, by omega⟩
  have cb := canonicalValue_lt_coreBoundN nest_pattern
  have agree := all_row_coreAgreement_N h3 (by decide : 1 ≤ 3) (fun _ _ h => h)
  have r : ∀ l, 1 ≤ l → l ≤ 3 → ∀ i j : Fin 4, nestRel l i j = true → R₃ l (f (p i)) (f (p j)) := fun l l1 l3 i j h =>
    (agree (f (p j)) ((great.2 (Set.mem_range_self _)).trans cb.le) l l3 _).2.2 (cov.2 l l3 _ _ ((nest_rel l3 i.2 j.2).2 h))
  have lt : ∀ i j : Fin 4, i < j → f (p i) < f (p j) := fun i j h => cov.1 h
  obtain ⟨a, T, aT, e, F, _⟩ := exists_least_third_pair (lt 1 2 (by decide)) (r 3 (by decide) (by decide) 1 2 (by decide))
  have m := Walls3OmegaPowOmegaClosure.first_row3_target_mem_posMinSet h3 aT e F
  rw [posMinSet_eq_canonicalRange (by decide) h3] at m
  obtain ⟨c, hc, eq⟩ := m
  exact ⟨T, a, F, aT, e, eq ▸ canonicalValue_lt_coreBoundN hc⟩

/-- Below `canonicalAnswer 2` the wall number `i` of order 3 is the value number `i` of order 2. -/
theorem agree_two (hi : i < canonicalAnswer 2) : i < canonicalAnswer 3 ∧ w i = lhVal i := by
  obtain ⟨T, a, F, aT, e, TC⟩ := first_pair
  refine ⟨?_, by rw [lhB_eq_lhValN_two_below_first h3 F aT e TC i hi, lhValN_two_eq]⟩
  have := hi.trans (first_target_index h3 F aT e TC).1
  rwa [thetaB_eq (exact_three h3) h3 (by decide)] at this

theorem kappa_two (hi : i < canonicalAnswer 2) (l : Order.IsSuccLimit i) : k i = kappaVal S2 i := by
  rw [← iSup_lhVal_eq_kappaVal_limit S2_presents l hi, ← iSup_lhB_eq_kappaB_limit h3 (by decide) l (ix (agree_two hi).1)]
  exact iSup_congr fun j => (agree_two (j.2.trans hi)).2

open LogicUnity.CrossRepo.DotWilkenHeight in
theorem kappa_fixed (hi : i ≤ nativeChainIndex 1) (e : ω ^ i = i) : i < canonicalAnswer 3 ∧ k i = i := by
  have h := HeightChainIndexMuDichotomy.stops_and_walls_of_eps_le_nativeChainIndex_one S2_presents hi e
  exact ⟨(agree_two h.1).1, (kappa_two h.1 (eps_limit e)).trans h.2.2.1⟩

theorem gamma_below : Γ₀ < canonicalAnswer 3 := (agree_two RnGammaZero.gamma0_lt_canonicalAnswer).1

theorem kappa_gamma : k Γ₀ = Γ₀ :=
  (kappa_fixed (HeightStopsSmallMuClosure.gamma0_lt_nativeChainIndex_one S2_presents).le RnGammaZero.omega0_opow_gamma0).2

theorem closed_gamma (hi : i < Γ₀) : w i < Γ₀ := by
  have := wk hi gamma_below
  rwa [kappa_gamma] at this

end LogicUnity.CrossRepo.RoadWalls3Law
