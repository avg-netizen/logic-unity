import LogicUnity.CrossRepo.DotWalls3TransfiniteFirstRoof

/-! The whole region before the first actual new roof has no
new hardwalls, and its initial ω many root-blocks admit the same
finite trace by repeated minimum translation. -/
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

theorem boost_first_roof_ge_root_omega {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    (T*boostLimit)*ω ≤ lhB R (coreBoundN 3) boostLimit := by
  let L:=T*boostLimit
  let H:=lhB R (coreBoundN 3) boostLimit
  have eq:L+H=H:=boost_first_roof_absorbs_root hR first zt edge
  have lp:0<L:=(boost_frontier_limitWalls hR first zt edge).1
  have all:∀ n:ℕ,L*(n:O)+H=H:=by
    intro n; induction n with
    | zero=>simp
    | succ n ih=>rw [Nat.cast_succ,mul_add,mul_one,add_assoc,eq,ih]
  change L*ω≤H
  rw [←Ordinal.iSup_natCast,(Ordinal.isNormal_mul_right lp).map_iSup
    (show BddAbove (Set.range fun n:ℕ=>(n:O)) from ⟨ω,by rintro _ ⟨n,rfl⟩;exact (Ordinal.natCast_lt_omega0 n).le⟩)]
  exact Ordinal.iSup_le fun n=>le_self_add.trans_eq (all n)

theorem local_hardWallConverse_before_first_new_roof {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (yb:y < lhB R (coreBoundN 3) boostLimit) (hw:HardWall R y):
    y∈PosMinSet R 3 := by
  by_cases lo:y<T*boostLimit
  · exact local_hardWallConverse_next_epsilon hR first zt edge lo hw
  · have idx:=boost_frontier_in_domain hR first zt edge
    have spec:=(kappaB_spec hR (by decide) idx).2
    rw [boost_frontier_kappa_unconditional hR first zt edge] at spec
    exact False.elim (hw _ (not_lt.mp lo) _ yb spec.1)

theorem local_hardWallConverse_root_omega {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (yb:y < (T*boostLimit)*ω) (hw:HardWall R y):
    y∈PosMinSet R 3 :=
  local_hardWallConverse_before_first_new_roof hR first zt edge
    (yb.trans_le (boost_first_roof_ge_root_omega hR first zt edge)) hw

#print axioms boost_first_roof_ge_root_omega
#print axioms local_hardWallConverse_before_first_new_roof
#print axioms local_hardWallConverse_root_omega
end LogicUnity.CrossRepo.DotWalls3Transfinite
