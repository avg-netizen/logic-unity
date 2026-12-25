import LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure

namespace LogicUnity.CrossRepo.DotWalls3Transfinite

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
open LogicUnity.CrossRepo.Walls3CaseBElimination
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_trans_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hkl : k ≤ level)
    {a b c : O} (h1 : rows k a b) (h2 : rows k b c) : rows k a c :=
  Proofs.N61.presented_row_trans hR hkl h1 h2

private lemma rows_down_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ level)
    {a b : O} (h : rows j a b) : rows i a b :=
  Proofs.N61.presented_row_down hR (hij.trans hj) hj hij h

private lemma rows_between1_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR hl hab hbc hac

private lemma hardWall_not_rows_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (_hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (rows_down_p hR hk1 hkl h)

private lemma posMinSet_subset_hardWall {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : H ∈ PosMinSet rows level) : HardWall rows H :=
  signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level hH)

private lemma min1_of_isLimitOfHardWalls {rows : Rows} {M : O}
    (hM : IsLimitOfHardWalls rows M) : Min1 (rows 1) M := by
  intro u hu hr
  obtain ⟨W, huW, hWM, hW⟩ := hM.2 u hu
  exact hW u huW.le M hWM hr

private lemma sub_lt_of_lt_add_p {a b c : O} (hab : a ≤ b) (hbc : b < a + c) : b - a < c := by
  have h : a + (b - a) < a + c := by rwa [Ordinal.add_sub_cancel_of_le hab]
  exact (add_lt_add_iff_left a).1 h

private lemma lt_add_pos_p (a : O) {b : O} (hb : 0 < b) : a < a + b := by
  simpa using (add_lt_add_iff_left a).2 hb


open Walls3OmegaPowOmegaClosure
private lemma mul_omega_eq_iSup_p {H : O} (hH0 : 0 < H) :
    H * ω = ⨆ n : ℕ, H * (n : O) := by
  have hN := Ordinal.isNormal_mul_right hH0
  rw [← Ordinal.iSup_natCast]
  exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩


/-- An exact first reach, ending at a positive hard wall, with all
its data kept independent of the ordinal index that produced it. -/
structure WallStage (rows:Rows) (level:ℕ) (M r:O):Prop where
  lim : IsLimitOfHardWalls rows M
  min1 : Min1 (rows 1) M
  reach : rows 1 M (M+r)
  least : ∀ M' < M, Min1 (rows 1) M' → ¬ rows 1 M' (M'+r)
  positive : M+r∈PosMinSet rows level
  wall : HardWall rows (M+r)
  endpoint : IsLh (rows 1) M (M+r)

variable {rows:Rows} {level:ℕ}

/-- Advance any exact stage, not just one represented by a natural
exponent. This is the successor clause of the wall-index tower. -/
theorem wallStage_succ (hR:presents (· ≤ level) false rows) (hl:1≤level)
    {M_k r_k:O} (S:WallStage rows level M_k r_k)
    (hrpos:0<r_k) (hr_posMin:r_k∈PosMinSet rows level) :
    WallStage rows level ((M_k+r_k)*ω) (r_k+1) := by
  obtain ⟨hLim_k, hMin1_k, hReach_k, hLeast_k, hPos_k, hHW_k, hIsLh_k⟩:=S
  let W_k:=M_k+r_k
  let M_next:=W_k*ω
  let r_next:=r_k+1
  have hMpos:0<M_k:=hLim_k.1
  have hr_next_eq:r_next=r_k+1:=rfl
  have hWk_pos:0<W_k:=hMpos.trans_le le_self_add
  have hMnext_eq:W_k*ω=M_next:=rfl
  have hLim_next : IsLimitOfHardWalls rows M_next := by
    rw [← hMnext_eq]
    exact isLimitOfHardWalls_mul_omega_N hR hl hHW_k hWk_pos
  have hMin1_next : Min1 (rows 1) M_next := min1_of_isLimitOfHardWalls hLim_next
  have hReach_next : rows 1 M_next (M_next + r_next) := by
    rw [hr_next_eq]
    refine rows1_limit_of_min1_reach_N hR hl hHW_k hWk_pos hMnext_eq.symm ?_ (r_k + 1) le_rfl
    intro K
    let κ : O := W_k * ((K + 1 : ℕ) : O) + M_k
    have hHW_K1 : HardWall rows (W_k * ((K + 1 : ℕ) : O)) :=
      hardWall_mul_nat hR hl hHW_k (K + 1)
    have hMk_pos : 0 < M_k :=
      hMpos
    have hlt1 : W_k * (K : O) < κ := by
      have h1 : W_k * (K : O) < W_k * ((K + 1 : ℕ) : O) :=
        (Ordinal.isNormal_mul_right hWk_pos).strictMono (by exact_mod_cast Nat.lt_succ_self K)
      exact h1.trans (lt_add_pos_p _ hMk_pos)
    have hlt2 : κ + r_k < M_next := by
      have hEq : κ + r_k = W_k * ((K + 2 : ℕ) : O) := by
        calc W_k * ((K + 1 : ℕ) : O) + M_k + r_k
            = W_k * ((K + 1 : ℕ) : O) + W_k := by rw [add_assoc]
          _ = W_k * (((K + 1 : ℕ) : O) + 1) := by rw [mul_add, mul_one]
          _ = W_k * ((K + 2 : ℕ) : O) := by
              congr 1
      rw [hEq, ← hMnext_eq]
      exact (Ordinal.isNormal_mul_right hWk_pos).strictMono (Ordinal.natCast_lt_omega0 (K + 2))
    have hκ_min1 : Min1 (rows 1) κ := by
      intro u hu hru
      by_cases hu_le : u ≤ W_k * ((K + 1 : ℕ) : O)
      · exact hHW_K1 u hu_le κ (lt_add_pos_p _ hMk_pos) hru
      · push Not at hu_le
        let u' : O := u - W_k * ((K + 1 : ℕ) : O)
        have hu_eq : W_k * ((K + 1 : ℕ) : O) + u' = u := Ordinal.add_sub_cancel_of_le hu_le.le
        have hu'_lt : u' < M_k := by
          rw [← hu_eq] at hu
          exact (add_lt_add_iff_left _).1 hu
        have hru' : rows 1 u' M_k :=
          (shift_iff_N hR hl hHW_K1 M_k u' hu'_lt.le 1 le_rfl hl).1 (hu_eq.symm ▸ hru)
        exact hMin1_k u' hu'_lt hru'
    have hκ_reach : rows 1 κ (κ + r_k) := by
      rw [add_assoc]
      exact (shift_iff_N hR hl hHW_K1 (M_k + r_k) M_k le_self_add 1 le_rfl hl).2 hReach_k
    exact ⟨κ, hlt1, hlt2, hκ_min1, hκ_reach⟩
  have hLeast_next : ∀ M' < M_next, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r_next) := by
    intro M' hM'_lt hM'_min1 hM'_reach
    rw [← hMnext_eq, mul_omega_eq_iSup_p hWk_pos] at hM'_lt
    obtain ⟨m0, hm0⟩ := Ordinal.lt_iSup_iff.1 hM'_lt
    let j0 : ℕ := Nat.find (⟨m0, hm0⟩ : ∃ m : ℕ, M' < W_k * (m : O))
    have hj0_lt : M' < W_k * (j0 : O) := Nat.find_spec (⟨m0, hm0⟩ : ∃ m : ℕ, M' < W_k * (m : O))
    have hj0_ne : j0 ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero, mul_zero] at hj0_lt
      exact (zero_le : 0 ≤ M').not_gt hj0_lt
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0_ne
    have hj_le : W_k * (j : O) ≤ M' := by
      by_contra hlt
      push Not at hlt
      have hle := Nat.find_min' (⟨m0, hm0⟩ : ∃ m : ℕ, M' < W_k * (m : O)) hlt
      omega
    have hj1_lt : M' < W_k * ((j + 1 : ℕ) : O) := by rw [hj] at hj0_lt; simpa using hj0_lt
    have hHW_j : HardWall rows (W_k * (j : O)) := hardWall_mul_nat hR hl hHW_k j
    have hHW_j1 : HardWall rows (W_k * ((j + 1 : ℕ) : O)) := hardWall_mul_nat hR hl hHW_k (j + 1)
    have htop_le : M' + r_next ≤ W_k * ((j + 1 : ℕ) : O) := by
      by_contra hgt
      push Not at hgt
      exact hHW_j1 M' hj1_lt.le (M' + r_next) hgt hM'_reach
    let M'' : O := M' - W_k * (j : O)
    have hM'_eq : W_k * (j : O) + M'' = M' := Ordinal.add_sub_cancel_of_le hj_le
    rcases eq_zero_or_pos M'' with hM''0 | hM''_pos
    · have hM'_eq_j : M' = W_k * (j : O) := by rw [← hM'_eq, hM''0, add_zero]
      rw [hM'_eq_j] at hM'_reach
      exact hHW_j (W_k * (j : O)) le_rfl (W_k * (j : O) + r_next)
        (lt_add_pos_p _ (hrpos.trans (lt_add_one r_k))) hM'_reach
    · rcases lt_or_ge M'' M_k with hlt_Mk | hge_Mk
      · have hM''_min1 : Min1 (rows 1) M'' := by
          intro u hu hru
          have hru' : rows 1 (W_k * (j : O) + u) M' := by
            rw [← hM'_eq]
            exact (shift_iff_N hR hl hHW_j M'' u hu.le 1 le_rfl hl).2 hru
          exact hM'_min1 (W_k * (j : O) + u)
            (hM'_eq ▸ (add_lt_add_iff_left _).2 hu) hru'
        have hM''_reach : rows 1 M'' (M'' + r_next) := by
          have h1 : rows 1 (W_k * (j : O) + M'') (W_k * (j : O) + (M'' + r_next)) := by
            rw [← add_assoc, hM'_eq]; exact hM'_reach
          exact (shift_iff_N hR hl hHW_j (M'' + r_next) M'' le_self_add 1 le_rfl hl).1 h1
        have hM''_reach_k : rows 1 M'' (M'' + r_k) :=
          rows_between1_p hR hl le_self_add
            ((add_le_add_iff_left M'').2 (hr_next_eq ▸ (lt_add_one r_k).le)) hM''_reach
        exact hLeast_k M'' hlt_Mk hM''_min1 hM''_reach_k
      · have hgt : W_k * ((j + 1 : ℕ) : O) < M' + r_next := by
          have hEq : W_k * ((j + 1 : ℕ) : O) = W_k * (j : O) + (M_k + r_k) := by
            rw [Nat.cast_succ, mul_add, mul_one]
          rw [hEq, ← hM'_eq, add_assoc, hr_next_eq, ← add_assoc M'']
          exact (add_lt_add_iff_left _).2
            ((add_le_add_left hge_Mk r_k).trans_lt (lt_add_one (M'' + r_k)))
        exact hgt.not_ge htop_le
  have hr_next_posMin : r_next ∈ PosMinSet rows level :=
    add_one_mem_posMinSet hR hl hr_posMin
  have hr_next_pos : 0 < r_next := hrpos.trans (lt_add_one r_k)
  have hPos_next : M_next + r_next ∈ PosMinSet rows level :=
    least_min1_reach_posMinSet hR hl hMin1_next hr_next_pos hReach_next hLeast_next hr_next_posMin
  have hHW_next : HardWall rows (M_next + r_next) :=
    posMinSet_subset_hardWall hR hl hPos_next
  have hIsLh_next : IsLh (rows 1) M_next (M_next + r_next) := by
    refine ⟨hReach_next, fun y hy => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hHW_next M_next le_self_add y hgt hy
  exact ⟨hLim_next, hMin1_next, hReach_next, hLeast_next, hPos_next, hHW_next, hIsLh_next⟩

#print axioms wallStage_succ
end LogicUnity.CrossRepo.DotWalls3Transfinite
