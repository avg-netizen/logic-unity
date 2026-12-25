import LogicUnity.CrossRepo.DotWalls3TransfiniteComponentRead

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

theorem ComponentRead.no_outgoing_three {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    {v:RowAnswer} (tr:ComponentRead T x y v):
    R 3 x y → ∀ c, y<c → ¬R 3 y c := by
  have m:Min1 (R 1) (epsilonRoot T):=boost_frontier_min1 hR first zt edge
  induction tr with
  | old _ tr=>exact tr.no_outgoing_three hR first zt edge
  | cut xl ly=>
    intro incoming
    exact False.elim (m _ xl (rowOne_between hR (by decide) xl.le ly
      (presented_row_down hR (by decide) (by decide:3≤3) (by decide:1≤3) incoming)))
  | root ly _=>
    intro incoming
    exact False.elim (Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) ly
      (presented_row_down hR (by decide) (by decide:3≤3) (by decide:2≤3) incoming) m)
  | @shift x y v xp xy inner ih=>
    intro incoming c yc outgoing
    have bc:epsilonRoot T≤c:=le_self_add.trans yc.le
    have eq:epsilonRoot T+(c-epsilonRoot T)=c:=Ordinal.add_sub_cancel_of_le bc
    have yy:y<c-epsilonRoot T:=(add_lt_add_iff_left _).1 (by rwa [eq])
    apply ih ((min1_shift_iff_N_all hR (by decide) m (by decide:1≤3) (by decide:3≤3)
      xp (xp.trans xy)).1 incoming) _ yy
    exact (min1_shift_iff_N_all hR (by decide) m (by decide:1≤3) (by decide:3≤3)
      (xp.trans xy) ((xp.trans xy).trans yy)).1 (eq.symm ▸ outgoing)

theorem rowThree_chain_middle_ge_epsilon_root_omega {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y c:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (xy:x<y) (yc:y<c) (rxy:R 3 x y) (ryc:R 3 y c):
    epsilonRoot T*ω ≤ y := by
  by_contra! lt
  obtain ⟨v,tr⟩:=ComponentRead.total (zero_le.trans_lt zt) y lt x xy
    (GlobalRead.total hR first zt edge)
  exact tr.no_outgoing_three hR first zt edge rxy c yc ryc

#print axioms ComponentRead.no_outgoing_three
#print axioms rowThree_chain_middle_ge_epsilon_root_omega
end LogicUnity.CrossRepo.DotWalls3Transfinite
