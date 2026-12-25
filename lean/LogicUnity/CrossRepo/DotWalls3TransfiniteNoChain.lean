import LogicUnity.CrossRepo.DotWalls3TransfiniteGlobalCompare

/-! No proper third-row edge with target below the new epsilon
frontier can be continued, even to a target outside the frontier. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

theorem GlobalRead.no_outgoing_three {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    {v:RowAnswer} (tr:GlobalRead T x y v):
    R 3 x y → ∀ c, y<c → ¬R 3 y c := by
  induction tr with
  | base xy yt =>
    intro incoming c yc outgoing
    have eq: _ = T := ((first_row3_base_iff hR first zt edge xy yt).1 incoming).2
    rw [eq] at yc outgoing
    have p:=first_row3_target_mem_posMinSet hR zt edge first
    have hw:HardWall R T:=signedMinSet_subset_hardWall hR (by decide)
      (posMinSet_subset_signedMinSet R 3 p)
    exact hw T le_rfl c yc (presented_row_down hR (by decide) (by decide:3≤3) (by decide:1≤3) outgoing)
  | hardCut mark xb by' =>
    intro incoming
    exact False.elim (mark.hard hR first zt edge _ xb _ by'
      (presented_row_down hR (by decide) (by decide:3≤3) (by decide:1≤3) incoming))
  | @hardShift b x y v mark xp xy inner ih =>
    intro incoming c yc outgoing
    have hw:=mark.hard hR first zt edge
    have bc:b≤c:=le_self_add.trans yc.le
    have eq:b+(c-b)=c:=Ordinal.add_sub_cancel_of_le bc
    have yy:y<c-b:=(add_lt_add_iff_left b).1 (by rwa [eq])
    apply ih ((shift_iff_N hR (by decide) hw y x xy.le 3 (by decide) (by decide)).1 incoming) _ yy
    exact (shift_iff_N hR (by decide) hw (c-b) y yy.le 3 (by decide) (by decide)).1
      (eq.symm ▸ outgoing)
  | minCut ap ae xm my =>
    intro incoming
    have S:=boost_stage hR first zt edge ap ae
    exact False.elim (S.min1 _ xm (rowOne_between hR (by decide) xm.le my
      (presented_row_down hR (by decide) (by decide:3≤3) (by decide:1≤3) incoming)))
  | minRoot ap ae eval my yw =>
    intro incoming
    have S:=boost_stage hR first zt edge ap ae
    exact False.elim (Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) my
      (presented_row_down hR (by decide) (by decide:3≤3) (by decide:2≤3) incoming) S.min1)
  | @minShift a x y v ap ae xp xy inner ih =>
    intro incoming c yc outgoing
    have m:Min1 (R 1) (towerM T a):=(boost_stage hR first zt edge ap ae).min1
    have bc:towerM T a≤c:=le_self_add.trans yc.le
    have eq:towerM T a+(c-towerM T a)=c:=Ordinal.add_sub_cancel_of_le bc
    have yy:y<c-towerM T a:=(add_lt_add_iff_left _).1 (by rwa [eq])
    apply ih ((min1_shift_iff_N_all hR (by decide) m (by decide:1≤3) (by decide:3≤3) xp (xp.trans xy)).1 incoming) _ yy
    exact (min1_shift_iff_N_all hR (by decide) m (by decide:1≤3) (by decide:3≤3)
      (xp.trans xy) ((xp.trans xy).trans yy)).1 (eq.symm ▸ outgoing)

theorem rowThree_chain_middle_ge_boost {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y c:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (xy:x<y) (yc:y<c) (rxy:R 3 x y) (ryc:R 3 y c):
    T*boostLimit ≤ y := by
  by_contra! lt
  obtain ⟨v,tr⟩:=GlobalRead.total hR first zt edge y lt x xy
  exact tr.no_outgoing_three hR first zt edge rxy c yc ryc

#print axioms GlobalRead.no_outgoing_three
#print axioms rowThree_chain_middle_ge_boost
end LogicUnity.CrossRepo.DotWalls3Transfinite
