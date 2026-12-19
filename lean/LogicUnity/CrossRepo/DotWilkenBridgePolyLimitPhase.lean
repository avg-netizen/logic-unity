import LogicUnity.CrossRepo.DotWilkenBridgePolyPhase

namespace LogicUnity.CrossRepo.DotWilkenBridgePolyLimitPhase
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1 rel1_le)
open RnKappaIndex (IsLh)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power)
open DotWilkenBridgePolyPhase (phase phase_power exponent_lt_corridor)
open RnCarlson2016Part1Sec2 (div_rem_unique)
noncomputable section
set_option maxHeartbeats 1300000

theorem relative_off_grid_limit_wall {a η : O} (E : (ω:O)^a=a) (ηa : η<a) (m : ℕ)
    (L : Order.IsSuccLimit η) :
    (∀ x<a*(a*(m:O)+η), ¬rel1 a x (a*(a*(m:O)+η))) ∧
    ∃ s<a, IsLh (rel1 a) (a*(a*(m:O)+η)) (a*(a*(m:O)+η)+s) := by
  have p := (admissible_epsilon E).1.pos
  obtain ⟨M,H⟩ := relative_cycle_limit_cell E (isSuccLimit_add (a*(m:O)) L) (exponent_lt_corridor E m ηa)
  refine ⟨M,?_⟩
  rcases H with ⟨⟨n,F⟩,_⟩|⟨r,l,R,_⟩
  · have J : a*(m:O)<a*(m:O)+η := lt_add_of_pos_right _ L.bot_lt
    have K : a*(m:O)+η<a*(m:O)+a := (add_lt_add_iff_left _).2 ηa
    have D : a∣a*(m:O)+η := ⟨((n+1:ℕ):O),F⟩
    exact (no_grid_between_successive p J K D).elim
  · exact ⟨r,l,R⟩

/-- The limit phase's terminal wall is in the same cell
formula as a successor phase, with no extra native grid. -/
theorem terminal_residue_at_limit_phase {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : (ω:O)^a=a) (ηa : η<a) (L : Order.IsSuccLimit η)
    (m : ℕ) (H : phase a m η=muVal R a) :
    ∃ r<kappaVal R a, lhVal a=nuVal R a (phase a m η)+kappaVal R a*(a*(m:O)+η)+r := by
  let t := a*(m:O)+η
  let k := kappaVal R a
  let v := nuVal R a (phase a m η)
  let start := a*t
  have ap := (admissible_epsilon E).1.pos
  have kp := (native_kappa_gt_one hR aA E).pos
  have tL : Order.IsSuccLimit t := isSuccLimit_add (a*(m:O)) L
  have Ft : (ω:O)^t=muVal R a := (phase_power E m η).symm.trans H
  have V : (ω:O)^t=phase a m η := (phase_power E m η).symm
  have K := power_limit_grid_cut_exact hR aA E tL.bot_lt Ft.le
  let f := fun g : Set.Iio t=>nuWidth R a ((ω:O)^g.val)/k
  have Eq (g : Set.Iio t) : f g=g.val+1 := by
    unfold f
    rw [width_of_folded_power hR aA E (g.2.trans (exponent_lt_corridor E m ηa))
      (((opow_lt_opow_iff_right one_lt_omega0).2 g.2).trans_eq Ft),Ordinal.mul_div_cancel _ kp.ne']
  have sup : (⨆ g,f g)=t := by
    refine le_antisymm (Ordinal.iSup_le fun g=>(Eq g).trans_le (tL.add_one_lt g.2).le) ?_
    apply le_of_forall_lt
    intro x hx
    exact ((lt_add_one x).trans_eq (Eq ⟨x,hx⟩).symm).trans_le (Ordinal.le_iSup f ⟨x,hx⟩)
  have K' : 0<start ∧ a∣start ∧ liftChart R a v start∈blockJBar R a (phase a m η) ∧
      ∀ γ<t, v+nuWidth R a ((ω:O)^γ)≤liftChart R a v start := by
    change 0<a*(⨆ g,f g) ∧ _ at K
    rw [sup,V] at K
    exact K
  obtain ⟨e,E1,E2,E3,E4,lo,hi⟩ :=
    terminal_power_component_cell_at hR aA E Ft K'.1
      (V.symm ▸ K'.2.2.1) (V.symm ▸ K'.2.2.2)
  obtain ⟨min,s,sa,S⟩ := relative_off_grid_limit_wall E ηa m L
  have root : relRoot a start=start := by
    apply le_antisymm (rel1_le (relRoot_reaches a start))
    exact not_lt.1 (fun h=>min _ h (relRoot_reaches a start))
  rw [root] at E2
  have eE : e=start+s := E2.unique S
  have eDiv : e/a=t := by
    rw [eE]
    exact (div_rem_unique sa (rfl : a*t+s=a*t+s)).1.symm
  rw [V,eDiv] at hi
  have base : liftChart R a v start=v+k*t := by
    change liftChart R a v (a*t)=_
    rw [←add_zero (a*t),lift_mul_add ap,kappaVal_zero hR,add_zero]
  rw [V] at lo
  have Lw : v+k*t≤lhVal a := base ▸ ((chart_strictMono hR aA E).monotone E1 |>.trans lo)
  let r := lhVal a-(v+k*t)
  have Rf : v+k*t+r=lhVal a := Ordinal.add_sub_cancel_of_le Lw
  have rk : r<k := by
    rw [mul_add_one,←add_assoc] at hi
    exact (add_lt_add_iff_left _).1 (Rf.trans_lt hi)
  exact ⟨r,rk,Rf.symm⟩

#print axioms terminal_residue_at_limit_phase
end
end LogicUnity.CrossRepo.DotWilkenBridgePolyLimitPhase
