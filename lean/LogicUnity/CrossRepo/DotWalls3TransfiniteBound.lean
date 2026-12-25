import LogicUnity.CrossRepo.DotWalls3TransfiniteBoundary
import LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination

/-! A least counterexample cannot occur at or below the entire
transfinite tower. The positive boundary wall absorbs the old
T·ω^ω obstruction, strictly beyond the full R₂ index. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

variable {rows:Rows} {level:ℕ}

theorem principal_mul_omega_le {δ A:O} (hp:Ordinal.IsPrincipal (·+·) δ)
    (pos:0 < A) (a:A<δ):A*ω≤δ:=by
  have sup:A*ω=⨆ n:ℕ,A*(n:O):=by
    rw [←Ordinal.iSup_natCast]
    exact (Ordinal.isNormal_mul_right pos).map_iSup ⟨ω,by rintro _ ⟨n,rfl⟩;exact (Ordinal.natCast_lt_omega0 n).le⟩
  rw [sup]
  apply Ordinal.iSup_le
  have each:∀ n:ℕ,A*(n:O)<δ:=by
    intro n
    induction n with
    | zero=>simpa using pos.trans a
    | succ n ih=>rw [Nat.cast_succ,mul_add,mul_one];exact hp ih a
  exact fun n=>(each n).le

theorem stage_below_least_wall (hR:presents (· ≤ level) false rows) (hl:1≤level)
    {H₀ M r:O} (hmin:IsLeastNonPosWall rows level H₀)
    (S:WallStage rows level M r) (hM:M≤prevWallSup rows H₀):
    M+r < prevWallSup rows H₀ := by
  let δ:=prevWallSup rows H₀
  have ml:M<δ:=by
    rcases hM.lt_or_eq with lt|eq
    · exact lt
    · have z:=leastNonPosWall_isLh hR hl hmin
      have he:H₀=M+r:=le_antisymm (S.endpoint.2 (eq.symm ▸ z.1)) (z.2 (eq ▸ S.endpoint.1))
      exact False.elim (hmin.2.1 (he ▸ S.positive))
  obtain ⟨W,mw,wδ,hw⟩:=(leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin).2 M ml
  have wt:M+r≤W:=by
    by_contra no
    exact hw M mw.le (M+r) (not_le.mp no) S.reach
  exact wt.trans_lt wδ

theorem least_wall_root_above_R2_tower {R:Rows} (hR:presents (· ≤ 3) false R)
    {H H₀:O} (hmin:IsLeastNonPosWall R 3 H₀) (hp:0 < H)
    (big:coreBound < H) (hw:HardWall R H) (absorb:root (R 1) H+H=H)
    (hH:H < prevWallSup R H₀) :
    ∀ a,0 < a → a < canonicalAnswer 2 →
      towerM H a+towerR H a < prevWallSup R H₀ := by
  let δ:=prevWallSup R H₀
  have prin:=leastNonPosWall_sup_isPrincipal hR (by decide) hmin
  have hP:=hmin.2.2 H (hH.trans (leastNonPosWall_sup_lt hR (by decide) hmin)) hw
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ap al
    have S:=R3_wallStage_transfinite hR hp big hw absorb hP a ap al
    apply stage_below_least_wall hR (by decide) hmin S
    by_cases suc:∃ b:O,a=b+1
    · obtain ⟨b,rfl⟩:=suc
      by_cases b0:b=0
      · subst b
        simpa [towerM] using principal_mul_omega_le prin hp hH
      · have bpos:0 < b:=pos_iff_ne_zero.2 b0
        have bl:b < canonicalAnswer 2:=(lt_add_one b).trans al
        have Wlt:=ih b (lt_add_one b) bpos bl
        rw [←towerM_succ hp big bpos bl]
        exact principal_mul_omega_le prin ((mul_pos hp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le le_self_add) Wlt
    · have lim:Order.IsSuccLimit a:=by
        refine Ordinal.isSuccLimit_iff.2 ⟨ap.ne',fun b ba=>?_⟩
        have ble:b+1≤a:=Order.add_one_le_of_lt ba.1
        exact ba.2 (lt_add_one b) (lt_of_le_of_ne ble (fun eq=>suc ⟨b,eq.symm⟩))
      rw [←towerM_limit hp lim]
      apply Ordinal.iSup_le
      intro ⟨b,bl⟩
      by_cases b0:b=0
      · subst b
        simpa [towerM] using hH.le
      · exact le_self_add.trans (ih b bl (pos_iff_ne_zero.2 b0) (bl.trans al)).le

theorem least_wall_root_above_full_R2_tower {R:Rows} (hR:presents (· ≤ 3) false R)
    {H H₀ T a:O} (hmin:IsLeastNonPosWall R 3 H₀) (hp:0 < H)
    (big:coreBound < H) (hw:HardWall R H) (absorb:root (R 1) H+H=H)
    (hH:H < prevWallSup R H₀)
    (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T) :
    towerM H (canonicalAnswer 2)+(H+T) < prevWallSup R H₀ := by
  have hP:=hmin.2.2 H (hH.trans (leastNonPosWall_sup_lt hR (by decide) hmin)) hw
  have S:=R3_wallStage_at_R2Answer hR hp big hw absorb hP first at' edge
  apply stage_below_least_wall hR (by decide) hmin S
  rw [←towerM_limit hp (canonicalAnswer_isSuccLimit (by decide:1≤2))]
  apply Ordinal.iSup_le
  intro ⟨b,bl⟩
  by_cases b0:b=0
  · subst b;simpa [towerM] using hH.le
  · exact le_self_add.trans
      (least_wall_root_above_R2_tower hR hmin hp big hw absorb hH b (pos_iff_ne_zero.2 b0) bl).le

theorem walls3_counterexample_root_gt_R2_exponential {R:Rows} (hR:presents (· ≤ 3) false R)
    {T a H₀:O} (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T)
    (hmin:IsLeastNonPosWall R 3 H₀):
    T*ω^(canonicalAnswer 2)+T+T < root (R 1) H₀ := by
  have big:coreBound < T:=(coreBound_lt_third_source hR at' edge).trans at'
  have hp:0 < T:=zero_le.trans_lt big
  have hP:T∈PosMinSet R 3:=first_row3_target_mem_posMinSet hR at' edge first
  have hw:HardWall R T:=signedMinSet_subset_hardWall hR (by decide)
    (posMinSet_subset_signedMinSet R 3 hP)
  have old: T*ω^ω≤prevWallSup R H₀:=by
    rw [←leastNonPosWall_root_eq_sup hR (by decide) hmin]
    exact (walls3_counterexample_root_ge_mul_omega_pow_omega hR first at' edge hmin).1
  have hH:T < prevWallSup R H₀:=by
    have h: T < T*ω^ω:=by
      simpa [towerM] using towerM_mono hp (a:=0) (b:=ω) Ordinal.omega0_pos
    exact h.trans_le old
  rw [leastNonPosWall_root_eq_sup hR (by decide) hmin,add_assoc]
  exact least_wall_root_above_full_R2_tower hR hmin hp big hw
    (first_third_root_eq_coreBound hR first at' edge).2 hH first at' edge

#print axioms walls3_counterexample_root_gt_R2_exponential
end LogicUnity.CrossRepo.DotWalls3Transfinite
