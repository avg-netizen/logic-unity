import LogicUnity.CrossRepo.DotWalls3TransfiniteGlobalRead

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
open RnGeneralCarlsonRecurrence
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

theorem GlobalRead.total {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    ∀ y < T*boostLimit,∀ x < y,∃ v,GlobalRead T x y v := by
  let B:=coreBoundN 3
  let C:=canonicalAnswer 2
  let W:=indexedWall R B T
  have tp:0 < T:=zero_le.trans_lt zt
  have room:∀ a < boostLimit,indexedR R B T a≤towerM T a:=by
    intro a ae
    rcases eq_zero_or_pos a with rfl|ap
    · have hz:lhB R B 0=0:=lhB_zero hR (by decide:1≤3) (coreBoundN_isSuccLimit (by decide:1≤3)).bot_lt
      simp [indexedR,towerM,hz]
    · exact boost_room hR first zt edge ap ae
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro yE x xy
    have upper:∀ a,0 < a→a < boostLimit→towerM T a≤y→y≤W a→∃ v,GlobalRead T x y v:=by
      intro a ap ae my yw
      rcases lt_trichotomy x (towerM T a) with xm|eq|mx
      · exact ⟨_,.minCut ap ae xm my⟩
      · subst x
        exact ⟨_,.minRoot ap ae (eval_indexedWall hR first zt edge ae) xy yw⟩
      · obtain ⟨xp,xy',ex,ey⟩:=unshift_pair mx xy
        have yy:y-towerM T a ≤ indexedR R B T a:=by
          apply (add_le_add_iff_left _).1
          rw [ey,←indexedWall_eq ap]
          exact yw
        have yl:y-towerM T a < y:= (yy.trans (room a ae)).trans_lt (mx.trans xy)
        obtain ⟨v,ev⟩:=ih _ yl (yl.trans yE) _ xy'
        exact ⟨v,by simpa only [ex,ey] using (GlobalRead.minShift ap ae xp xy' ev)⟩
    have byStage:∀ a < boostLimit,y≤W a→∃ v,GlobalRead T x y v:=by
      intro a
      induction a using Ordinal.limitRecOn with
      | zero=>intro _ yw;exact ⟨_,.base xy (by simpa [W,indexedWall] using yw)⟩
      | add_one a inner=>
        intro ae yw
        have ap:0 < a+1:=zero_le.trans_lt (lt_add_one a)
        have ae':a < boostLimit:=(lt_add_one a).trans ae
        by_cases ym:y < towerM T (a+1)
        · have wp:0 < W a:=
            (mul_pos tp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le (towerM_le_indexedWall R B T a)
          have ym':y < W a*ω:=by rwa [indexedWall_mul_omega (room a ae')]
          obtain ⟨k,ky,yk⟩:=cut_block wp (zero_le.trans_lt xy) ym'
          have mark:EvalHardMark T (W a*(k:O)):=
            ⟨towerM C a,boost_index_in_limit ae',W a,eval_indexedWall hR first zt edge ae',k,rfl⟩
          by_cases xs:x≤W a*(k:O)
          · exact ⟨_,.hardCut mark xs ky⟩
          · obtain ⟨xp,xy',ex,ey⟩:=unshift_pair (not_le.mp xs) xy
            have yb:y-W a*(k:O)≤W a:=(add_le_add_iff_left _).1 (by rwa [ey])
            -- The smaller remainder can be compared by the outer y-induction,
            -- unless the cut was zero, in which case the earlier-stage
            -- induction consumes exactly the same pair.
            by_cases zeroCut:k=0
            · subst k
              exact inner ae' (by simpa using yk)
            · have bp:0 < W a*(k:O):=mul_pos wp (by exact_mod_cast Nat.pos_of_ne_zero zeroCut)
              have yr:y-W a*(k:O) < y:=by
                -- Since the remainder is at most W a and the cut is at least W a,
                -- y lies strictly above the whole remainder.
                have le:W a≤W a*(k:O):=by
                  simpa using (Ordinal.isNormal_mul_right wp).monotone
                    (show (1:O)≤(k:O) by exact_mod_cast Nat.one_le_iff_ne_zero.2 zeroCut)
                exact yb.trans_lt (le.trans_lt ky)
              obtain ⟨v,ev⟩:=ih _ yr (yr.trans yE) _ xy'
              exact ⟨v,by simpa only [ex,ey] using (GlobalRead.hardShift mark xp xy' ev)⟩
        · exact upper _ ap ae (not_lt.mp ym) yw
      | limit a lim inner=>
        intro ae yw
        by_cases ym:y < towerM T a
        · haveI:Small.{0} (Set.Iio a):=small_Iio _
          rw [←towerM_limit tp lim] at ym
          obtain ⟨i,hi⟩:=Ordinal.lt_iSup_iff.1 ym
          exact inner i.1 i.2 (i.2.trans ae) (hi.le.trans (towerM_le_indexedWall R B T i.1))
        · exact upper a lim.bot_lt ae (not_lt.mp ym) yw
    have ym:y < towerM T boostLimit:=by unfold towerM; rwa [boostLimit_epsilon]
    rw [←boostM_sup tp] at ym
    obtain ⟨k,yk⟩:=Ordinal.lt_iSup_iff.1 ym
    have ke:boostIndex k < boostLimit:=
      (boostIndex_lt_succ k).trans_le (Ordinal.le_iSup boostIndex (k+1))
    exact byStage (boostIndex k) ke (yk.le.trans (towerM_le_indexedWall R B T _))

theorem R3_global_compare_by_R2_first_edge {R:Rows}
    (hR:presents (· ≤ 3) false R) {T z x y:O}
    (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (xy:x < y) (yb:y < T*boostLimit):
    ∃ v,GlobalRead T x y v ∧
      (∀ k,1≤k→k≤3→(R k x y↔v.baseHolds z T k)) := by
  obtain ⟨v,tr⟩:=GlobalRead.total hR first zt edge y yb x xy
  refine ⟨v,tr,fun k hk1 hk3=>(tr.sound hR first zt edge hk1 hk3).trans ?_⟩
  cases v with
  | none=>rfl
  | one=>rfl
  | base u w=>
    obtain ⟨uw,wt⟩:=tr.output_bounded u w rfl
    change R k u w ↔ if k≤2 then R3FirstBound.S2 k u w else u=z∧w=T
    split
    · exact R3FirstReduct.lower_two_agreement_of_rowTargets hR first w wt k (by assumption) u
    · have eq:k=3:=by omega
      subst k
      exact first_row3_base_iff hR first zt edge uw wt

#print axioms GlobalRead.total
#print axioms R3_global_compare_by_R2_first_edge
end LogicUnity.CrossRepo.DotWalls3Transfinite
