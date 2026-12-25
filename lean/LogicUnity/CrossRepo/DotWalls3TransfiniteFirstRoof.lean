import LogicUnity.CrossRepo.DotWalls3TransfiniteBeyond

/-! The actual first roof at the new epsilon index absorbs its
entire root on the left. This is a genuine stopping obstruction
for ordinary exponential-tower extension, not a missing index. -/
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

theorem boost_frontier_limitWalls {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    IsLimitOfHardWalls R (T*boostLimit) := by
  refine ⟨mul_pos (zero_le.trans_lt zt) boostLimit_isSuccLimit.bot_lt,?_⟩
  intro u hu
  rw [←boost_frontier_is_wall_sup hR first zt edge] at hu
  obtain ⟨i,ui⟩:=Ordinal.lt_iSup_iff.1 hu
  exact ⟨_,ui,lhB_below_boost_frontier hR first zt edge i.2,
    lhB_wall (boost_input_positive hR first zt edge i.2).1⟩

theorem boost_frontier_reach_below {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    {rho:O} (rl:rho<T*boostLimit):R 1 (T*boostLimit) (T*boostLimit+rho) := by
  let L:=T*boostLimit
  let B:=coreBoundN 3
  have tp:0<T:=zero_le.trans_lt zt
  apply rows1_limit_of_isLimitOfHardWalls_min1_reach hR (by decide)
    (boost_frontier_limitWalls hR first zt edge) (ρ:=rho) ?_ rho le_self_add
  intro b bl
  change b<L at bl
  rw [show L=towerM T boostLimit by unfold L towerM;rw [boostLimit_epsilon],
    ←boostM_sup tp] at bl
  obtain ⟨k,bk⟩:=Ordinal.lt_iSup_iff.1 bl
  rw [←boost_frontier_is_wall_sup hR first zt edge] at rl
  obtain ⟨i,ri⟩:=Ordinal.lt_iSup_iff.1 rl
  let a:=max (boostIndex k) i.1
  have ae:a<boostLimit:=max_lt (boost_index_lt_limit k) i.2
  have ap:0<a:= (boost_all hR first zt edge k).pos.trans_le (le_max_left _ _)
  have bl':b<towerM T a:=bk.trans_le ((towerM_mono tp).monotone (le_max_left _ _))
  have sh:=boost_stage hR first zt edge ap ae
  have li:lhB R B i.1 ≤ lhB R B a:=by
    rcases (le_max_right (boostIndex k) i.1).lt_or_eq with lt|eq
    · exact (lhB_strictMono lt (boost_input_positive hR first zt edge ae).1).le
    · rw [eq]
  have rr:rho ≤ indexedR R B T a:=ri.le.trans (li.trans (le_add_self))
  have upper:towerM T a+rho ≤ indexedWall R B T a:=by
    rw [indexedWall_eq ap]
    exact (add_le_add_iff_left _).2 rr
  exact ⟨_,bl',upper.trans_lt (boostWall_lt_frontier hR first zt edge ae),sh.min1,
    rowOne_between hR (by decide) le_self_add ((add_le_add_iff_left _).2 rr) sh.reach⟩

theorem boost_frontier_reach_double {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    R 1 (T*boostLimit) (T*boostLimit+T*boostLimit) := by
  let L:=T*boostLimit
  have Lp:0<L:= (boost_frontier_limitWalls hR first zt edge).1
  have cof:∀ p<L+L,∃ q<L,p<L+q:=by
    intro p pp
    rcases lt_or_ge p L with below|above
    · exact ⟨0,Lp,by simpa using below⟩
    · have sub:p-L<L:=(add_lt_add_iff_left L).1 (by rwa [Ordinal.add_sub_cancel_of_le above])
      have sub' : p-L < (⨆ i:Set.Iio boostLimit,lhB R (coreBoundN 3) i.1) :=
        sub.trans_eq (boost_frontier_is_wall_sup hR first zt edge).symm
      obtain ⟨i,si⟩:=Ordinal.lt_iSup_iff.1 sub'
      exact ⟨_,lhB_below_boost_frontier hR first zt edge i.2,
        (Ordinal.add_sub_cancel_of_le above) ▸ ((add_lt_add_iff_left L).2 si)⟩
  change R 1 L (L+L)
  apply rowOne_right_at_limit hR (by decide) (by simpa using (add_lt_add_iff_left L).2 Lp)
  · intro p pp
    obtain ⟨q,ql,pq⟩:=cof p pp
    exact ⟨L+q,(add_lt_add_iff_left L).2 ql,pq⟩
  · intro p lp pp
    obtain ⟨q,ql,pq⟩:=cof p pp
    exact rowOne_between hR (by decide) lp pq.le (boost_frontier_reach_below hR first zt edge ql)

theorem boost_first_roof_absorbs_root {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    T*boostLimit+lhB R (coreBoundN 3) boostLimit=lhB R (coreBoundN 3) boostLimit := by
  let L:=T*boostLimit
  let H:=lhB R (coreBoundN 3) boostLimit
  have idx:=boost_frontier_in_domain hR first zt edge
  have hk:=boost_frontier_kappa_unconditional hR first zt edge
  have spec:= (kappaB_spec hR (by decide) idx).2
  rw [hk] at spec
  have reach:R 1 L H:=spec.1
  have lh:L≤H:=presented_row_le hR (by decide) reach
  have Lp:0<L:=(boost_frontier_limitWalls hR first zt edge).1
  have shifted:R 1 (L+L) (L+H):=
    (min1_shift_iff_N_all hR (by decide) (boost_frontier_min1 hR first zt edge)
      (by decide:1≤1) (by decide:1≤3) Lp (Lp.trans_le lh)).2 reach
  have full:R 1 L (L+H):=presented_row_trans hR (by decide)
    (boost_frontier_reach_double hR first zt edge) shifted
  apply le_antisymm
  · by_contra! gt
    exact (lhB_wall idx) L lh _ gt full
  · exact le_add_self

#print axioms boost_frontier_reach_double
#print axioms boost_first_roof_absorbs_root
end LogicUnity.CrossRepo.DotWalls3Transfinite
