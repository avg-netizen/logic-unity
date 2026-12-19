import LogicUnity.CrossRepo.DotWilkenBridgeRelativeWallAdd

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeWallCoordinate
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1 rel1_le)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RnKappaIndex (IsLh)
open DotWilkenHeight RelativeBelowEpsilonCaps RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd
noncomputable section
set_option maxHeartbeats 1100000

theorem division_cell_exact {k x q : O} (kp : 0<k)
    (lo : k*q≤x) (hi : x<k*(q+1)) : x/k=q := by
  apply le_antisymm
  · exact Order.le_of_lt_succ ((Ordinal.lt_mul_iff_div_lt kp.ne').1 hi)
  · by_contra! Z
    have N : x < k*(x/k+1) := (Ordinal.lt_mul_iff_div_lt kp.ne').2 (lt_add_one _)
    exact (N.trans_le (mul_le_mul_right (Order.add_one_le_of_lt Z) k)).not_ge lo

theorem native_terminal_wall_div_at_limit {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : (ω:O)^a=a)
    (L : Order.IsSuccLimit η) (M : (ω:O)^η=muVal R a) :
    let k := kappaVal R a
    lhVal a/k=nuVal R a (muVal R a)/k+relativeWallIndex a (a*η)/a := by
  let k := kappaVal R a
  let v := nuVal R a ((ω:O)^η)
  let q := limitPowerCut R a η
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR aA E).pos
  have ap := a1.pos
  have P := power_limit_grid_cut_exact hR aA E (pos_iff_ne_zero.2 L.ne_bot) M.le
  obtain ⟨z,_,W,_,_,lo,hi⟩ :=
    terminal_power_component_cell_at hR aA E M P.1 P.2.2.1 P.2.2.2
  have K := (limitPowerCut_roots_cofinal hR aA E L M.le).2.2
  have J := limitPowerCut_index hR aA E L M.le (fun g gl =>
    native_power_root_sandwich hR aA E (((opow_lt_opow_iff_right one_lt_omega0).2 gl).trans_eq M))
  have root : relRoot a q=q := by
    refine le_antisymm (rel1_le (relRoot_reaches _ _)) (not_lt.1 ?_)
    exact fun lt => K _ lt (relRoot_reaches _ _)
  have Q : relKappa a (a*η)=q :=
    relKappa_eq_of_isKappaIndex ((isKappaIndex_iff_relativeIndex).2 ⟨K,J⟩)
  change IsLh (rel1 a) (relRoot a q) z at W
  rw [root,←Q] at W
  have Z : z=relativeWallIndex a (a*η) := (relLh_eq_of_isLh W).symm
  have d : k∣v := (nuVal_mem_nuSet hR a1 aA ai M.le).2.1
  have V : k*(v/k)=v := by
    have D := Ordinal.div_add_mod v k
    rw [Ordinal.mod_eq_zero_of_dvd d,add_zero] at D
    exact D
  change liftChart R a v z≤lhVal a at lo
  change lhVal a<v+k*(z/a+1) at hi
  have G : a*(z/a)≤z := le_self_add.trans_eq (Ordinal.div_add_mod z a)
  have Gl := ((chart_strictMono (v:=v) hR aA E).monotone G).trans lo
  rw [←add_zero (a*(z/a)),lift_mul_add ap,kappaVal_zero hR,add_zero] at Gl
  have Lw : k*(v/k+z/a)≤lhVal a := by
    rw [mul_add,V]
    exact Gl
  have Hi : lhVal a<k*(v/k+z/a+1) := by
    rw [add_assoc,mul_add,V]
    exact hi
  have C := division_cell_exact kp Lw Hi
  change lhVal a/k=nuVal R a (muVal R a)/k+relativeWallIndex a (a*η)/a
  rw [←M,←Z]
  exact C

theorem native_terminal_wall_div_at_successor {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : (ω:O)^a=a)
    (M : (ω:O)^(η+1)=muVal R a) :
    let k := kappaVal R a
    lhVal a/k=nuVal R a (muVal R a)/k+powerWidthIdx R a η := by
  let k := kappaVal R a
  let v := nuVal R a ((ω:O)^(η+1))
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR aA E).pos
  have nt := ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one η)).trans_eq M
  obtain ⟨r,rk,W⟩ := successor_power_terminal_residue hR aA E M
  rw [←powerWidthIdx_mul hR aA E nt] at W
  have d : k∣v := (nuVal_mem_nuSet hR a1 aA ai M.le).2.1
  have V : k*(v/k)=v := by
    have D := Ordinal.div_add_mod v k
    rw [Ordinal.mod_eq_zero_of_dvd d,add_zero] at D
    exact D
  change lhVal a=v+k*powerWidthIdx R a η+r at W
  change lhVal a/k=nuVal R a (muVal R a)/k+powerWidthIdx R a η
  have G : lhVal a=k*(v/k+powerWidthIdx R a η)+r := by rw [mul_add,V]; exact W
  rw [←M,G,Ordinal.mul_add_div _ kp.ne',Ordinal.div_eq_zero_of_lt rk,add_zero]

#print axioms division_cell_exact
#print axioms native_terminal_wall_div_at_limit
#print axioms native_terminal_wall_div_at_successor
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeWallCoordinate
