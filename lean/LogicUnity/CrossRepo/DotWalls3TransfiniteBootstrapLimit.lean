import LogicUnity.CrossRepo.DotWalls3TransfiniteBootstrap
import LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence

/-! Iterate the proved self-extension at every natural round and
take its actual supremum. The index limit is the least epsilon
strictly above the full R2 answer. No finite ceiling remains. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

noncomputable def boostIndex:ℕ→O
  | 0=>canonicalAnswer 2
  | k+1=>towerM (canonicalAnswer 2) (boostIndex k)

noncomputable def boostLimit:O:=⨆ k:ℕ,boostIndex k

theorem boostIndex_lt_succ:∀ k,boostIndex k < boostIndex (k+1) := by
  intro k
  induction k with
  | zero=>
    have Cp:0 < canonicalAnswer 2:=zero_lt_canonicalAnswerN (by decide)
    change canonicalAnswer 2 < towerM (canonicalAnswer 2) (canonicalAnswer 2)
    simpa [towerM] using towerM_mono Cp Cp
  | succ k ih=>exact towerM_mono (zero_lt_canonicalAnswerN (by decide)) ih

theorem boostIndex_mono:StrictMono boostIndex:=strictMono_nat_of_lt_succ boostIndex_lt_succ

theorem boostLimit_gt_C:canonicalAnswer 2 < boostLimit:=
  (boostIndex_lt_succ 0).trans_le (Ordinal.le_iSup boostIndex 1)

theorem boostLimit_fixed:towerM (canonicalAnswer 2) boostLimit=boostLimit := by
  let C:=canonicalAnswer 2
  have Cp:0 < C:=zero_lt_canonicalAnswerN (by decide)
  have norm:Order.IsNormal (towerM C):=
    (Ordinal.isNormal_mul_right Cp).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
  calc towerM C boostLimit=(⨆ k:ℕ,towerM C (boostIndex k)):=
      norm.map_iSup Ordinal.bddAbove_of_small
    _=boostLimit:=by
      apply le_antisymm
      · exact Ordinal.iSup_le fun k=>Ordinal.le_iSup boostIndex (k+1)
      · exact Ordinal.iSup_le fun k=>(boostIndex_lt_succ k).le.trans
          (Ordinal.le_iSup (fun k:ℕ=>towerM C (boostIndex k)) k)

theorem boostLimit_epsilon:ω^boostLimit=boostLimit := by
  apply le_antisymm
  · have C1:1≤canonicalAnswer 2:=Order.one_le_iff_pos.2 (zero_lt_canonicalAnswerN (by decide))
    calc ω^boostLimit ≤ towerM (canonicalAnswer 2) boostLimit := by
          unfold towerM
          simpa using mul_le_mul_left C1 (ω^boostLimit)
      _=boostLimit:=boostLimit_fixed
  · exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0

theorem boostLimit_le_every_larger_epsilon {e:O} (Ce:canonicalAnswer 2 < e)
    (eps:ω^e=e):boostLimit≤e := by
  let C:=canonicalAnswer 2
  have Cp:0 < C:=zero_lt_canonicalAnswerN (by decide)
  have elim:Order.IsSuccLimit e:=by
    rw [←eps]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (Cp.trans Ce).ne'
  have prod:C*e=e:=by
    apply le_antisymm
    · have norm:=Ordinal.isNormal_mul_right Cp
      calc C*e = C*(⨆ i:Set.Iio e,i.1):=by rw [elim.iSup_Iio]
        _=(⨆ i:Set.Iio e,C*i.1):=by
          haveI:Small.{0} (Set.Iio e):=small_Iio _
          haveI:Nonempty (Set.Iio e):=⟨⟨0,elim.bot_lt⟩⟩
          exact norm.map_iSup Ordinal.bddAbove_of_small
        _≤e:=Ordinal.iSup_le fun i=>(RnCarlsonPart2SecondRecurrence.epsilon_mul_lt eps Ce i.2).le
    · simpa using mul_le_mul_left (Order.one_le_iff_pos.2 Cp) e
  have fixed:towerM C e=e:=by unfold towerM;rw [eps,prod]
  apply Ordinal.iSup_le
  intro k
  induction k with
  | zero=>exact Ce.le
  | succ k ih=>exact ((towerM_mono Cp).monotone ih).trans_eq fixed

theorem boost_all {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    ∀ k,R3Bootstrap R T (boostIndex k) := by
  intro k
  induction k with
  | zero=>exact bootstrap_initial hR first zt edge
  | succ k ih=>exact bootstrap_step hR first zt edge ih

theorem boostM_sup {T:O} (tp:0 < T):
    (⨆ k:ℕ,towerM T (boostIndex k))=towerM T boostLimit := by
  have norm:Order.IsNormal (towerM T):=
    (Ordinal.isNormal_mul_right tp).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
  exact (norm.map_iSup Ordinal.bddAbove_of_small).symm

theorem local_hardWallConverse_next_epsilon {R:Rows}
    (hR:presents (· ≤ 3) false R) {T z y:O}
    (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (yb:y < T*boostLimit) (hw:HardWall R y):y∈PosMinSet R 3 := by
  have tp:0 < T:=zero_le.trans_lt zt
  have ym:y < towerM T boostLimit:=by unfold towerM; rwa [boostLimit_epsilon]
  rw [←boostM_sup tp] at ym
  obtain ⟨k,hk⟩:=Ordinal.lt_iSup_iff.1 ym
  exact (boost_all hR first zt edge k).complete _ (hk.le.trans (towerM_le_indexedWall R (coreBoundN 3) T (boostIndex k))) hw

theorem least_wall_root_at_least_next_epsilon {R:Rows}
    (hR:presents (· ≤ 3) false R) {T z H₀:O}
    (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (hmin:IsLeastNonPosWall R 3 H₀):T*boostLimit≤root (R 1) H₀ := by
  have tp:0 < T:=zero_le.trans_lt zt
  have eq:towerM T boostLimit=T*boostLimit:=by unfold towerM;rw [boostLimit_epsilon]
  rw [leastNonPosWall_root_eq_sup hR (by decide) hmin,←eq,←boostM_sup tp]
  apply Ordinal.iSup_le
  intro k
  let Q:=indexedWall R (coreBoundN 3) T (boostIndex k)
  have S:=boost_all hR first zt edge k
  have hw:HardWall R Q:=by
    change HardWall R (indexedWall R (coreBoundN 3) T (boostIndex k))
    rw [←S.index_eq]
    exact lhB_wall S.idx
  have hlt:Q < H₀:=by
    by_contra! bad
    exact hmin.2.1 (S.complete H₀ bad hmin.1)
  have hbdd:BddAbove {H:O|HardWall R H∧H < H₀}:=⟨H₀,fun _ h=>h.2.le⟩
  exact (towerM_le_indexedWall R (coreBoundN 3) T (boostIndex k)).trans
    (le_csSup hbdd ⟨hw,hlt⟩)

#print axioms boostLimit_epsilon
#print axioms local_hardWallConverse_next_epsilon
#print axioms least_wall_root_at_least_next_epsilon
end LogicUnity.CrossRepo.DotWalls3Transfinite
