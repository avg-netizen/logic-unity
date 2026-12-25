import LogicUnity.CrossRepo.DotWalls3TransfiniteSuccessor

/-! General limit clause for the exact wall-stage construction.
Both the sites and the reaches are cofinal, while the last advance
in the reach is supplied by an actual lower-row reflection, not a
new successor assumption at the large site. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

variable {rows:Rows} {level:ℕ}

theorem wallStage_limit (hR:presents (· ≤ level) false rows) (hl:1≤level)
    {lam N ρ q:O} (hlam:Order.IsSuccLimit lam) (M r:O→O)
    (Mmono:∀ i j,i < j → j < lam → M i < M j)
    (rmono:∀ i j,i < j → j < lam → r i < r j)
    (hN:(⨆ i:Set.Iio lam,M i.1)=N) (hρ:(⨆ i:Set.Iio lam,r i.1)=ρ)
    (hstage:∀ i,0 < i → i < lam → WallStage rows level (M i) (r i))
    (inside:∀ i,0 < i → i < lam → M i+r i < N)
    (posρ:0<ρ) (hq:ρ≤q) (bridge:rows 1 ρ q)
    (qpos:q∈PosMinSet rows level) :
    WallStage rows level N q := by
  haveI : Small.{0} (Set.Iio lam) := small_Iio _
  have one_lt: (1:O) < lam:=by simpa [Order.succ_eq_add_one] using hlam.succ_lt hlam.bot_lt
  have hposN:0<N:=by
    have S:=hstage 1 zero_lt_one one_lt
    exact S.lim.1.trans_le (le_self_add.trans (inside 1 zero_lt_one one_lt).le)
  have every_cof:∀ B < N,∀ a < lam,∃ i,0 < i ∧ i < lam ∧ B < M i ∧ r a≤r i:=by
    intro B hB a ha
    rw [←hN] at hB
    obtain ⟨i,hi⟩:=Ordinal.lt_iSup_iff.1 hB
    let j:=max 1 (max i.1 a)
    have hj: j < lam:=max_lt one_lt (max_lt i.2 ha)
    have hji:i.1≤j:=(le_max_left _ _).trans (le_max_right _ _)
    have hja:a≤j:=(le_max_right _ _).trans (le_max_right _ _)
    refine ⟨j,zero_lt_one.trans_le (le_max_left _ _),hj,?_,?_⟩
    · rcases hji.lt_or_eq with h|h
      · exact hi.trans (Mmono _ _ h hj)
      · simpa [h] using hi
    · rcases hja.lt_or_eq with h|h
      · exact (rmono _ _ h hj).le
      · rw [h]
  have hLim:IsLimitOfHardWalls rows N:=by
    refine ⟨hposN,fun B hB=>?_⟩
    obtain ⟨i,ip,il,bi,_⟩:=every_cof B hB 0 hlam.bot_lt
    exact ⟨M i+r i,bi.trans_le le_self_add,inside i ip il,(hstage i ip il).wall⟩
  have minN:Min1 (rows 1) N:=by
    intro u hu edge
    obtain ⟨W,uw,wn,hw⟩:=hLim.2 u hu
    exact hw u uw.le N wn edge
  have reflect_i : ∀ a < lam,rows 1 N (N+r a) := by
    intro a ha
    apply rows1_limit_of_isLimitOfHardWalls_min1_reach hR hl hLim
      (ρ:=r a) ?_ (r a) (lt_add_one _).le
    intro B hB
    obtain ⟨i,ip,il,bi,ri⟩:=every_cof B hB a ha
    have S:=hstage i ip il
    exact ⟨M i,bi,((add_le_add_iff_left (M i)).2 ri).trans_lt (inside i ip il),S.min1,
      rowOne_between hR hl le_self_add ((add_le_add_iff_left _).2 ri) S.reach⟩
  have rlt:∀ i < lam,r i<ρ:=by
    intro i hi
    have i1:i+1 < lam:=by simpa [Order.succ_eq_add_one] using hlam.succ_lt hi
    have leρ:r (i+1)≤ρ:=by rw [←hρ];exact Ordinal.le_iSup (fun x:Set.Iio lam=>r x.1) ⟨i+1,i1⟩
    exact (rmono _ _ (lt_add_one i) i1).trans_le leρ
  have reachρ:rows 1 N (N+ρ):=by
    have cofinal:∀ p < N+ρ,∃ i < lam,p < N+r i:=by
      intro p hp
      by_cases pn:p < N
      · exact ⟨1,one_lt,pn.trans_le le_self_add⟩
      · have pn':N≤p:=not_lt.mp pn
        have sub:p-N < ρ:=by
          apply (add_lt_add_iff_left N).mp
          rwa [Ordinal.add_sub_cancel_of_le pn']
        rw [←hρ] at sub
        obtain ⟨i,hi⟩:=Ordinal.lt_iSup_iff.1 sub
        refine ⟨i.1,i.2,?_⟩
        rw [←Ordinal.add_sub_cancel_of_le pn']
        exact (add_lt_add_iff_left N).2 hi
    apply rowOne_right_at_limit hR hl (by simpa using (add_lt_add_iff_left N).2 posρ)
    · intro p hp
      obtain ⟨i,hi,pi⟩:=cofinal p hp
      exact ⟨N+r i,(add_lt_add_iff_left N).2 (rlt i hi),pi⟩
    · intro z hz hz'
      obtain ⟨i,hi,zi⟩:=cofinal z hz'
      exact rowOne_between hR hl hz zi.le (reflect_i i hi)
  have reachq:rows 1 N (N+q):=by
    have e:rows 1 (N+ρ) (N+q):=
      (min1_shift_iff_N_all hR hl minN le_rfl hl posρ (posρ.trans_le hq)).2 bridge
    exact Proofs.N61.presented_row_trans hR hl reachρ e
  have least:∀ N' < N,Min1 (rows 1) N'→¬rows 1 N' (N'+q):=by
    intro N' hN' hn' he
    obtain ⟨i,ip,il,bi,_⟩:=every_cof N' hN' 0 hlam.bot_lt
    have S:=hstage i ip il
    exact S.least N' bi hn' (rowOne_between hR hl le_self_add
      ((add_le_add_iff_left _).2 ((rlt i il).le.trans hq)) he)
  have topPos:=least_min1_reach_posMinSet hR hl minN (posρ.trans_le hq) reachq least qpos
  have wall:HardWall rows (N+q):=signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level topPos)
  refine ⟨hLim,minN,reachq,least,topPos,wall,reachq,?_⟩
  intro y hy
  by_contra bad
  exact wall N le_self_add y (not_le.mp bad) hy

#print axioms wallStage_limit
end LogicUnity.CrossRepo.DotWalls3Transfinite
