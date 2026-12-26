-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3IsoCoreClosure; 117 of 1016 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.Walls3PureBlockReduction

/-! # Walls3IsoCoreClosure

5 of the 43 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3IsoCoreClosure:
`min1_iff_isLimitOfHardWalls_of_isSuccLimit`.
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreClosure

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open LogicUnity.CrossRepo.RnBeyondCore (coreBound_mul_omega_lt_third_source)

open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open LogicUnity.CrossRepo.Walls3IsominimalCore

open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega

open LogicUnity.CrossRepo.Walls3PureBlockReduction

open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 2. Limit Characterization `Min1 (rows 1) L ↔ IsLimitOfHardWalls rows L` -/

section LimitMin1

variable {rows : Rows} {n : ℕ}

/-- Every hard wall `H` has `H + 1` as a hard wall in pure `presents (· ≤ n) false rows` (`n ≥ 1`). -/
theorem hardWall_add_one_N (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hH : HardWall rows H) : HardWall rows (H + 1) := by
  intro u hu y hy hr
  rcases lt_or_eq_of_le hu with hlt | rfl
  · have huH : u ≤ H := Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hlt)
    exact hH u huH y ((lt_add_one H).trans hy) hr
  · exact not_rows_succ_left_N hR hn le_rfl hn hy hr

/-- Every strict limit of hard walls is `Min1 (rows 1)`. -/
theorem min1_of_isLimitOfHardWalls_N
    {L : O} (hL : IsLimitOfHardWalls rows L) : Min1 (rows 1) L := by
  intro u hu hr
  obtain ⟨H, huH, hHL, hHW⟩ := hL.2 u hu
  exact hHW u huH.le L hHL hr

/-- If `δ` is a limit of hard walls and no hard wall lies in `[δ, L)`, then `rows 1 δ y` holds
for every `y` with `δ ≤ y < L`. -/
theorem rowOne_below_of_no_hardWall_between (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ L : O} (hδ_min1 : Min1 (rows 1) δ)
    (hno : ∀ H, δ ≤ H → H < L → ¬ HardWall rows H) :
    ∀ y, δ ≤ y → y < L → rows 1 δ y := by
  have L1 := rowOneLaws_N hR hn
  intro y hδy hyL
  by_contra hnot
  -- The set of `z` reached from `δ` by `rows 1` is bounded above by `y`.
  have hbdd : ∀ z, rows 1 δ z → z < y := by
    intro z hz
    by_contra hge
    push Not at hge
    exact hnot (L1.between hz hδy hge)
  -- Let `S := { z | rows 1 δ z }`; it is nonempty (`δ ∈ S`) and bounded above by `y`.
  -- Let `M := sSup S ≤ y < L`. Then `M` is a hard wall in `[δ, L)`, contradiction!
  let S : Set O := { z | rows 1 δ z }
  have hSne : S.Nonempty := ⟨δ, L1.refl δ⟩
  have hSbdd : BddAbove S := ⟨y, fun z hz => (hbdd z hz).le⟩
  set M := sSup S
  have hδM : δ ≤ M := le_csSup hSbdd (L1.refl δ)
  have hMy : M ≤ y := csSup_le hSne (fun z hz => (hbdd z hz).le)
  have hML : M < L := hMy.trans_lt hyL
  have hMW : HardWall rows M := by
    intro u hu w hw hr
    by_cases hu_lt : u < δ
    · exact min1_not_rows_lt_N hR hn hδ_min1 le_rfl hn hu_lt (hδM.trans hw.le) hr
    · have hδu : δ ≤ u := not_lt.mp hu_lt
      -- Either `u ∈ S` (if `u = M` and `M ∈ S`, or `u < M` so `∃ z ∈ S, u ≤ z`).
      have hδu_r : rows 1 δ u := by
        rcases lt_or_eq_of_le hu with huM | rfl
        · obtain ⟨z, hzS, huz⟩ := exists_lt_of_lt_csSup hSne huM
          exact L1.between hzS hδu huz.le
        · -- `u = M`: if `M` is a limit of `S`, `rowOne_right_at_limit` gives `rows 1 δ M`.
          by_cases hMS : M ∈ S
          · exact hMS
          · have hδ_lt_M : δ < M := lt_of_le_of_ne hδM (fun h => hMS (h ▸ L1.refl δ))
            have hM_lim : ∀ a < M, ∃ b < M, a < b := by
              intro a ha
              obtain ⟨z, hzS, haz⟩ := exists_lt_of_lt_csSup hSne ha
              have hz_lt_M : z < M := lt_of_le_of_ne (le_csSup hSbdd hzS) (fun h => hMS (h ▸ hzS))
              exact ⟨z, hz_lt_M, haz⟩
            exact Proofs.N61.rowOne_right_at_limit hR hn hδ_lt_M hM_lim (fun d hδd hdM => by
              obtain ⟨z, hzS, hdz⟩ := exists_lt_of_lt_csSup hSne hdM
              exact L1.between hzS hδd hdz.le)
      have hδw : rows 1 δ w := L1.trans hδu_r hr
      exact hw.not_ge (le_csSup hSbdd hδw)
  exact hno M hδM hML hMW

/-- **Exact limit characterization (`min1_iff_isLimitOfHardWalls_of_isSuccLimit`):**
In every pure `presents (· ≤ n) false rows` (`n ≥ 1`), a limit ordinal `L` is `≤₁`-minimal
if and only if it is a strict limit of hard walls. -/
theorem min1_iff_isLimitOfHardWalls_of_isSuccLimit (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {L : O} (hL : Order.IsSuccLimit L) :
    Min1 (rows 1) L ↔ IsLimitOfHardWalls rows L := by
  constructor
  · intro hmin
    refine ⟨hL.pos, ?_⟩
    intro γ hγ
    by_contra hnone
    push Not at hnone
    -- No hard wall lies in `(γ, L)`. Let `δ := sSup { H | H < L ∧ HardWall rows H }`.
    let Wset : Set O := { H | H < L ∧ HardWall rows H }
    have hWne : Wset.Nonempty := ⟨0, hL.pos, hardWall_zero hR hn⟩
    have hWbdd : BddAbove Wset := ⟨γ, fun H hH => by
      by_contra hgt
      push Not at hgt
      exact hnone H hgt hH.1 hH.2⟩
    set δ := sSup Wset
    have hδ_le_γ : δ ≤ γ := csSup_le hWne (fun H hH => by
      by_contra hgt; push Not at hgt; exact hnone H hgt hH.1 hH.2)
    have hδL : δ < L := hδ_le_γ.trans_lt hγ
    have hδ_not_wall : ¬ HardWall rows δ := by
      intro hδW
      have hδ1W : HardWall rows (δ + 1) := hardWall_add_one_N hR hn hδW
      have hδ1L : δ + 1 < L := by
        simpa [Order.succ_eq_add_one] using hL.succ_lt hδL
      have hle : δ + 1 ≤ δ := le_csSup hWbdd ⟨hδ1L, hδ1W⟩
      exact (lt_add_one δ).not_ge hle
    have hδ_lim : IsLimitOfHardWalls rows δ := by
      have hδ_pos : 0 < δ := by
        by_contra h0
        have hEq : δ = 0 := le_antisymm (le_of_not_gt h0) zero_le
        exact hδ_not_wall (hEq ▸ hardWall_zero hR hn)
      refine ⟨hδ_pos, ?_⟩
      intro a ha
      obtain ⟨H, hHW, haH⟩ := exists_lt_of_lt_csSup hWne ha
      have hH_lt_δ : H < δ := lt_of_le_of_ne (le_csSup hWbdd hHW) (fun h => hδ_not_wall (h ▸ hHW.2))
      exact ⟨H, haH, hH_lt_δ, hHW.2⟩
    have hδ_min1 : Min1 (rows 1) δ := min1_of_isLimitOfHardWalls_N hδ_lim
    have hno_between : ∀ H, δ ≤ H → H < L → ¬ HardWall rows H := by
      intro H hδH hHL hHW
      have hle : H ≤ δ := le_csSup hWbdd ⟨hHL, hHW⟩
      have hEq : H = δ := le_antisymm hle hδH
      exact hδ_not_wall (hEq ▸ hHW)
    have hbelow : ∀ y, δ ≤ y → y < L → rows 1 δ y :=
      rowOne_below_of_no_hardWall_between hR hn hδ_min1 hno_between
    have hreach : rows 1 δ L :=
      Proofs.N61.rowOne_right_at_limit hR hn hδL
        (fun a ha => hL.isSuccPrelimit.lt_iff_exists_lt.mp ha) hbelow
    exact hmin δ hδL hreach
  · exact min1_of_isLimitOfHardWalls_N

end LimitMin1

end LogicUnity.CrossRepo.Walls3IsoCoreClosure
