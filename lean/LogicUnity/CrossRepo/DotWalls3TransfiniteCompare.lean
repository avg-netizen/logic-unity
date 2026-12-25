import LogicUnity.CrossRepo.DotWalls3TransfiniteRead

/-! Every strict pair through the full R2-indexed R3 boundary has a
finite arithmetic comparison trace. The induction is on the
ordinal wall index and never asks the original row predicates
outside the base interval. -/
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

private theorem cut_block {B y:O} (bp:0 < B) (yp:0 < y) (yb:y < B*ω):
    ∃ k:ℕ,B*(k:O) < y∧y≤B*(k:O)+B := by
  have sup:B*ω=⨆ n:ℕ,B*(n:O):=by
    rw [←Ordinal.iSup_natCast]
    exact (Ordinal.isNormal_mul_right bp).map_iSup ⟨ω,by rintro _ ⟨n,rfl⟩;exact (Ordinal.natCast_lt_omega0 n).le⟩
  rw [sup] at yb
  obtain ⟨m,hm⟩:=Ordinal.lt_iSup_iff.1 yb
  let ex:∃ n:ℕ,y≤B*(n:O):=⟨m,hm.le⟩
  let n:=Nat.find ex
  have hn : y≤B*(n:O):=Nat.find_spec ex
  have np:n≠0:=by intro h;rw [h,Nat.cast_zero,mul_zero] at hn;exact yp.not_ge hn
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero np
  refine ⟨k,?_,?_⟩
  · by_contra! no
    have le':n≤k:=Nat.find_min' ex no
    omega
  · rw [hk,Nat.cast_succ,mul_add,mul_one] at hn
    exact hn

private theorem unshift_pair {s x y:O} (sx:s < x) (xy:x < y):
    0 < x-s ∧ x-s < y-s ∧ s+(x-s)=x ∧ s+(y-s)=y := by
  have ex:=Ordinal.add_sub_cancel_of_le sx.le
  have ey:=Ordinal.add_sub_cancel_of_le (sx.trans xy).le
  have xp:0 < x-s:=by
    apply pos_iff_ne_zero.2
    intro eq
    rw [eq,add_zero] at ex
    exact sx.ne ex
  exact ⟨xp,(add_lt_add_iff_left s).1 (by rwa [ex,ey]),ex,ey⟩

private theorem small_total {T x y:O} (xy:x < y) (yt:y≤T+T):
    ∃ v,TowerRead T x y v := by
  by_cases h:y≤T
  · exact ⟨_,.base xy h⟩
  · have ty:T < y:=not_le.mp h
    have mark:TowerHardMark T T:=⟨0,(zero_le : (0:O)≤canonicalAnswer 2),1,by simp [towerWall]⟩
    by_cases xs:x≤T
    · exact ⟨_,.hardCut mark xs ty⟩
    · obtain ⟨xp,xy',ex,ey⟩:=unshift_pair (not_le.mp xs) xy
      have yt':y-T≤T:=(add_le_add_iff_left T).1 (by rwa [ey])
      refine ⟨.base (x-T) (y-T),?_⟩
      simpa only [ex,ey] using (TowerRead.hardShift mark xp xy' (.base xy' yt'))

theorem TowerRead.total_at_stage {T:O} (tp:0 < T) (big:coreBound < T):
    ∀ a≤canonicalAnswer 2, ∀ x y,x < y → y≤towerWall T a → ∃ v,TowerRead T x y v := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih=>
    intro ac x y xy yw
    rcases eq_zero_or_pos a with rfl|ap
    · rw [towerWall_zero] at yw
      exact ⟨_,.base xy yw⟩
    by_cases ym:y < towerM T a
    · by_cases su:∃ b:O,a=b+1
      · obtain ⟨b,rfl⟩:=su
        have bl:b < canonicalAnswer 2:=(lt_add_one b).trans_le ac
        let W:=towerWall T b
        have wp:0 < W:=(mul_pos tp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le (towerM_le_wall T b)
        have ym':y < W*ω:=by rwa [towerWall_mul_omega tp big bl]
        obtain ⟨k,ky,yk⟩:=cut_block wp (zero_le.trans_lt xy) ym'
        have mark:TowerHardMark T (W*(k:O)):=⟨b,bl.le,k,rfl⟩
        by_cases xs:x≤W*(k:O)
        · exact ⟨_,.hardCut mark xs ky⟩
        · obtain ⟨xp,xy',ex,ey⟩:=unshift_pair (not_le.mp xs) xy
          have yb:y-W*(k:O)≤W:=(add_le_add_iff_left _).1 (by rwa [ey])
          obtain ⟨v,rv⟩:=ih b (lt_add_one b) bl.le _ _ xy' yb
          exact ⟨v,by simpa only [ex,ey] using (TowerRead.hardShift mark xp xy' rv)⟩
      · have lim:Order.IsSuccLimit a:=by
          refine Ordinal.isSuccLimit_iff.2 ⟨ap.ne',fun b ba=>?_⟩
          have ble:b+1≤a:=Order.add_one_le_of_lt ba.1
          exact ba.2 (lt_add_one b) (lt_of_le_of_ne ble (fun eq=>su ⟨b,eq.symm⟩))
        haveI:Small.{0} (Set.Iio a):=small_Iio _
        rw [←towerM_limit tp lim] at ym
        obtain ⟨b,by'⟩:=Ordinal.lt_iSup_iff.1 ym
        exact ih b.1 b.2 (b.2.le.trans ac) x y xy
          (by'.le.trans (towerM_le_wall T b.1))
    · have my:towerM T a≤y:=not_lt.mp ym
      rcases lt_trichotomy x (towerM T a) with xm|xeq|mx
      · exact ⟨_,.minCut ap ac xm my⟩
      · subst x
        exact ⟨_,.minRoot ap ac xy yw⟩
      · obtain ⟨xp,xy',ex,ey⟩:=unshift_pair mx xy
        have yq:y-towerM T a≤towerOffset T a:=by
          apply (add_le_add_iff_left (towerM T a)).1
          rw [ey,←towerWall_eq ap]
          exact yw
        obtain ⟨v,rv⟩:=small_total xy' (yq.trans (towerOffset_le big ac))
        exact ⟨v,by simpa only [ex,ey] using (TowerRead.minShift ap ac xp xy' rv)⟩

/-- The finite comparison reduction through the entire new interval,
now past T·ω^(canonicalAnswer 2), without row data beyond T. -/
theorem R3_compare_through_R2_exponential {R:Rows}
    (hR:presents (· ≤ 3) false R) {T a x y:O}
    (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T)
    (xy:x < y) (yb:y≤T*ω^(canonicalAnswer 2)+T+T):
    ∃ v,TowerRead T x y v ∧
      (∀ k,1≤k→k≤3→(R k x y↔v.holds R k)) ∧
      (∀ u w,v=.base u w→u < w∧w≤T) := by
  have big:coreBound < T:=(coreBound_lt_third_source hR at' edge).trans at'
  have yw:y≤towerWall T (canonicalAnswer 2):=by
    rw [towerWall_eq (zero_lt_canonicalAnswerN (by decide)),towerOffset,if_pos rfl]
    simpa [towerM,add_assoc] using yb
  obtain ⟨v,rv⟩:=TowerRead.total_at_stage (zero_le.trans_lt big) big _ le_rfl _ _ xy yw
  exact ⟨v,rv,fun k hk1 hk3=>rv.sound hR first at' edge hk1 hk3,rv.output_bounded⟩

#print axioms TowerRead.total_at_stage
#print axioms R3_compare_through_R2_exponential
end LogicUnity.CrossRepo.DotWalls3Transfinite
