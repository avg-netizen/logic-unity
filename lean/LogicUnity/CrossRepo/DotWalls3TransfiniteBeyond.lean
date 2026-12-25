import LogicUnity.CrossRepo.DotWalls3TransfiniteBoundaryRoot
import LogicUnity.CrossRepo.LineagesImage

/-! The new epsilon-boundary component really exists below the
pure R3 core; the first third-row triple is already strictly beyond
its root. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open LogicUnity.CrossRepo.Lineages
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

theorem triple_middle_gt_frontier {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y c:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (xy:x<y) (yc:y<c) (rxy:R 3 x y) (ryc:R 3 y c):
    T*boostLimit < y := by
  have le:=rowThree_chain_middle_ge_boost hR first zt edge xy yc rxy ryc
  refine lt_of_le_of_ne le ?_
  intro eq
  exact (boost_frontier_min1 hR first zt edge) x (eq.symm ▸ xy)
    (eq.symm ▸ presented_row_down hR (by decide) (by decide:3≤3) (by decide:1≤3) rxy)

theorem canonical_triple_beyond_boost {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    T*boostLimit < canonicalValue 3 tripleCode := by
  obtain ⟨f,cov,great⟩:=(canonicalValue_spec triple_pattern).1
  let i:Fin (size tripleCode):=⟨0,by rw [triple_size]; decide⟩
  let j:Fin (size tripleCode):=⟨1,by rw [triple_size]; decide⟩
  let k:Fin (size tripleCode):=⟨2,by rw [triple_size]; decide⟩
  have ij:i<j:=by decide
  have jk:j<k:=by decide
  have eij:rel tripleCode 3 i j:=(triple_rel le_rfl (by decide) (by decide)).2 (by decide)
  have ejk:rel tripleCode 3 j k:=(triple_rel le_rfl (by decide) (by decide)).2 (by decide)
  have cb:canonicalValue 3 tripleCode<coreBoundN 3:=canonicalValue_lt_coreBoundN triple_pattern
  have fit (u:Fin (size tripleCode)):f u≤coreBoundN 3:=
    (great.2 (Set.mem_range_self u)).trans cb.le
  have agree:=all_row_coreAgreement_N hR (by decide:1≤3)
    (fun _ _ h=>h)
  have h₁:R 3 (f i) (f j):= (agree (f j) (fit j) 3 le_rfl (f i)).2.2
    (cov.2 3 le_rfl i j eij)
  have h₂:R 3 (f j) (f k):= (agree (f k) (fit k) 3 le_rfl (f j)).2.2
    (cov.2 3 le_rfl j k ejk)
  exact (triple_middle_gt_frontier hR first zt edge (cov.1 ij) (cov.1 jk) h₁ h₂).trans_le
    (great.2 (Set.mem_range_self j))

theorem boost_frontier_in_domain {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    boostLimit<thetaB R (coreBoundN 3) := by
  let H:=canonicalValue 3 tripleCode
  have Hb:T*boostLimit<H:=canonical_triple_beyond_boost hR first zt edge
  have hw:HardWall R H:=canonical_hardWall_N (by decide) hR ⟨H,_,triple_pattern,rfl⟩
  obtain ⟨i,iB,eq⟩:=exists_index_of_mem_wallsBelow (rows:=R)
    (B:=coreBoundN 3) ⟨canonicalValue_lt_coreBoundN triple_pattern,hw⟩
  have ile : boostLimit ≤ i := by
    by_contra! bad
    apply Hb.not_ge
    unfold H
    rw [←eq]
    exact (lhB_below_boost_frontier hR first zt edge bad).le
  exact ile.trans_lt iB

theorem boost_frontier_kappa_unconditional {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    kappaB R (coreBoundN 3) boostLimit=T*boostLimit :=
  boost_frontier_kappa hR first zt edge (boost_frontier_in_domain hR first zt edge)

#print axioms triple_middle_gt_frontier
#print axioms canonical_triple_beyond_boost
#print axioms boost_frontier_in_domain
#print axioms boost_frontier_kappa_unconditional
end LogicUnity.CrossRepo.DotWalls3Transfinite
