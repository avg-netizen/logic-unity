import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenHeightLimitRank

namespace LogicUnity.CrossRepo.DotWilkenBridgeNextEpsOvershoot
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel1_le)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps
open RelativeKappaWallRecurrence NativeMuFirstLevel
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeBHOTerminalWall (a c)
open DotWilkenBridgeGlobalWall
noncomputable section
set_option maxHeartbeats 850000

theorem native_nextEps_limit_cut {R : Rows} (hR : presents (·≤2) false R)
    {x : O} (xA : x<A) (E : (ω:O)^x=x) (C : nextEps x≤muVal R x) :
    limitPowerCut R x (nextEps x)=nextEps x := by
  let d := nextEps x
  have D : (ω:O)^d=d := nextEps_isEps x
  have L := eps_isSuccLimit D
  have M : (ω:O)^d≤muVal R x := D.symm ▸ C
  have P (g : O) (gd : g<d) := native_power_root_sandwich hR xA E
    (((opow_lt_opow_iff_right one_lt_omega0).2 gd).trans_le M)
  have rank := limitPowerCut_index hR xA E L M P
  have ad := NativeMuFirstLevel.mul_absorb E D (lt_nextEps x)
  rw [ad] at rank
  have K := (limitPowerCut_roots_cofinal hR xA E L M).2.2
  exact ((relKappa_eq_of_isKappaIndex ((isKappaIndex_iff_relativeIndex).2 ⟨K,rank⟩)).symm.trans
    (relKappa_nextEps (addIndec_of_eps E) (nextEps_spec x)).2)

theorem native_wall_strictly_exceeds_nextEps_pair_of_overshoot {R : Rows}
    (hR : presents (·≤2) false R) {x : O} (xA : x<A) (E : (ω:O)^x=x)
    (C : nextEps x<muVal R x) :
    nextEps x*(ω+1)<lhVal x := by
  let d := nextEps x
  have D : (ω:O)^d=d := nextEps_isEps x
  have L := eps_isSuccLimit D
  have M : (ω:O)^d<muVal R x := D.symm ▸ C
  obtain ⟨x1,xi⟩ := admissible_epsilon E
  have xp := zero_lt_one.trans x1
  obtain ⟨z,_,W,_,inGrid,outGrid⟩ := native_power_limit_cap hR xA E L M
  have K := (limitPowerCut_roots_cofinal hR xA E L M.le).2.2
  change RnKappaIndex.IsLh (rel1 x) (relRoot x (limitPowerCut R x d)) z at W
  rw [native_nextEps_limit_cut hR xA E C.le] at K W
  have root : relRoot x d=d := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.1 (fun lt => K _ lt (relRoot_reaches _ _))
  rw [root] at W
  have P : d*(ω+1)≤z := W.2 ((firstRelativePair_eps E).reach_top)
  have B : d*(ω+1)≤powerCap R x d := by
    by_cases t : ∃ j, z=x*(j+1)
    · exact (inGrid t).symm ▸ P
    · rw [outGrid t]; exact P.trans le_self_add
  have U : powerCap R x d≤nuWidth R x d := by
    have f := powerWidthIdx_mul hR xA E M
    rw [D] at f
    exact (mul_le_mul_left (le_kappaVal hR xA) (powerWidthIdx R x d)).trans_eq f
  obtain ⟨η,ηp,μ⟩ := muVal_exists_opow hR xA E
  have limit : Order.IsSuccLimit (muVal R x) := μ.symm ▸ isSuccLimit_omega0_opow ηp
  have i : d+1 < muVal R x := limit.add_one_lt C
  have t : d+1+1≤muVal R x := (limit.add_one_lt i).le
  have V := nuVal_lt_nuVal_iff hR x1 xA xi i.le t
  have Q : d*(ω+1)≤nuVal R x (d+1) :=
    (B.trans (U.trans le_add_self)).trans_eq (nuWidth_endpoint hR xA E C)
  exact (Q.trans_lt (V.2 (lt_add_one _))).trans_le (nuVal_mem_nuSet hR x1 xA xi t).1.2

theorem native_mu_eq_nextEps_of_wall_eq_pair {R : Rows}
    (hR : presents (·≤2) false R) {x : O} (xA : x<A) (E : (ω:O)^x=x)
    (K : kappaVal R x<nextEps x) (W : lhVal x=nextEps x*(ω+1)) :
    muVal R x=nextEps x := by
  apply le_antisymm
  · by_contra! C
    exact (native_wall_strictly_exceeds_nextEps_pair_of_overshoot hR xA E C).ne W.symm
  · by_contra! C
    have L := wall_lt_eps_of_mu_lt_nextEps hR xA E (nextEps_spec x)
      C (nextEps_isEps x) K
    rw [W,mul_add_one] at L
    exact L.not_ge le_add_self

theorem native_wall_reaches_nextEps_pair_if_admitted {R : Rows}
    (hR : presents (·≤2) false R) {x : O} (xA : x<A) (E : (ω:O)^x=x)
    (C : nextEps x≤muVal R x) :
    nextEps x*(ω+1)≤lhVal x := by
  rcases C.lt_or_eq with C|C
  · exact (native_wall_strictly_exceeds_nextEps_pair_of_overshoot hR xA E C).le
  let d := nextEps x
  have D : (ω:O)^d=d := nextEps_isEps x
  have M : (ω:O)^d=muVal R x := D.trans C
  have L := eps_isSuccLimit D
  have cut := power_limit_grid_cut_exact hR xA E (pos_iff_ne_zero.2 L.ne_bot) M.le
  obtain ⟨z,_,W,_,_,J,_⟩ :=
    terminal_power_component_cell_at hR xA E M cut.1 cut.2.2.1 cut.2.2.2
  have K := (limitPowerCut_roots_cofinal hR xA E L M.le).2.2
  change RnKappaIndex.IsLh (rel1 x) (relRoot x (limitPowerCut R x d)) z at W
  rw [native_nextEps_limit_cut hR xA E C.le] at K W
  have root : relRoot x d=d := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.1 (fun lt => K _ lt (relRoot_reaches _ _))
  rw [root] at W
  have P : d*(ω+1)≤z := W.2 ((firstRelativePair_eps E).reach_top)
  have ad := NativeMuFirstLevel.mul_absorb E D (lt_nextEps x)
  let v := nuVal R x ((ω:O)^d)
  have V : liftChart R x v (d*(ω+1))=v+kappaVal R x*(d*(ω+1)) := by
    have Z : x*(d*(ω+1))+0=d*(ω+1) := by rw [add_zero,←mul_assoc,ad]
    calc
      _ = liftChart R x v (x*(d*(ω+1))+0) := congrArg (liftChart R x v) Z.symm
      _ = _ := by rw [lift_mul_add (zero_lt_one.trans (admissible_epsilon E).1),
        kappaVal_zero hR,add_zero]
  have U : d*(ω+1)≤liftChart R x v (d*(ω+1)) := by
    rw [V]
    have N : (1:O) ≤ kappaVal R x := (admissible_epsilon E).1.le.trans (le_kappaVal hR xA)
    exact ((one_mul _).symm.trans_le (mul_le_mul_left N _)).trans le_add_self
  exact U.trans (((chart_strictMono (v:=v) hR xA E).monotone P).trans J)

theorem BHO_mu_match_of_actual_wall_eq {R : Rows} (hR : presents (·≤2) false R)
    (aA : a<A) (K : kappaVal R a<c) (W : lhVal a=(Wilken2021W98RecursiveEmptyScopeKappa.trackingPair [] a).total) :
    muVal R a=Wilken2021.muBase 1 a := by
  have E : (ω:O)^a=a := by
    change Wilken2021.IsEps (towerID 1)
    rw [towerID_eq_thetaSup]
    exact HeightTowerLocChains.isEps_thetaSup 1
  rw [HeightRichWilkenMuTowerExact.muBase_one_towerID_one]
  apply native_mu_eq_nextEps_of_wall_eq_pair hR aA E K
  rw [W,BHO_global_wilken_wall_exact,mul_add_one]

#print axioms native_wall_reaches_nextEps_pair_if_admitted
#print axioms BHO_mu_match_of_actual_wall_eq
#print axioms native_nextEps_limit_cut
#print axioms native_wall_strictly_exceeds_nextEps_pair_of_overshoot
#print axioms native_mu_eq_nextEps_of_wall_eq_pair
end
end LogicUnity.CrossRepo.DotWilkenBridgeNextEpsOvershoot
