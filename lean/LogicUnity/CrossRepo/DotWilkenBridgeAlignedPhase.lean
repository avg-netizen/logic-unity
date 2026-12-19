import LogicUnity.CrossRepo.DotWilkenBridgePolyLimitPhase

namespace LogicUnity.CrossRepo.DotWilkenBridgeAlignedPhase
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1 rel1_le)
open RnKappaIndex (IsLh Min1 Wall)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power)
open DotWilkenBridgePolyPhase
open DotWilkenBridgeRepeatingCriticalTransport (cycle)
noncomputable section
set_option maxHeartbeats 1250000

theorem cycle_nat_end {a : O} (E : (ω:O)^a=a) {m : ℕ} (M : 0<m) :
    cycle a*(m:O)=a*(a*(m:O)+1) := by
  have N := stage_mark_value (a:=a) (η:=1) E zero_lt_one M
  change (a+1)*(m:O)+(1-1)=a*(m:O)+1 at N
  rw [Ordinal.sub_self,add_zero] at N
  rw [cycle,mul_assoc,N]

theorem cycle_nat_start_coeff {a : O} (E : (ω:O)^a=a) (m : ℕ) :
    (a+1)*(m:O)+a=a*((m+1:ℕ):O) := by
  have a1 := (admissible_epsilon E).1
  have h1 := (admissible_epsilon E).2.2 1 a1
  induction m with
  | zero => simp
  | succ m ih =>
    have C : ((m+1:ℕ):O)=(m:O)+1 := Nat.cast_succ m
    calc
      (a+1)*((m+1:ℕ):O)+a = ((a+1)*(m:O)+(a+1))+a := by rw [C,mul_add_one]
      _ = ((a+1)*(m:O)+a)+a := by rw [add_assoc,add_assoc (a:O) 1 a,h1,←add_assoc]
      _ = a*((m+1:ℕ):O)+a := by rw [ih]
      _ = a*((m+2:ℕ):O) := by rw [show ((m+2:ℕ):O)=((m+1:ℕ):O)+1 from Nat.cast_succ (m+1),mul_add_one]

theorem relative_aligned_wall {a : O} (E : (ω:O)^a=a) {m : ℕ} (M : 0<m) :
    IsLh (rel1 a) (a*(a*(m:O))) (a*(a*(m:O)+1)) ∧
    Wall (rel1 a) (a*(a*(m:O)+1)) := by
  have ap := (admissible_epsilon E).1.pos
  have lim := NativeMuFirstLevel.eps_limit E ap
  obtain ⟨n,N⟩ := Nat.exists_eq_succ_of_ne_zero M.ne'
  subst m
  have W := relative_cycle_wall_mul_nat E (n+1)
  change Wall (rel1 a) (cycle a*((n+1:ℕ):O)) at W
  rw [cycle_nat_end E (Nat.succ_pos n)] at W
  refine ⟨?_,W⟩
  have S := (relative_first_crossing_cell lim).2.1
  rw [E] at S
  have d : a∣cycle a*(n:O) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have J := relative_grid_restart_lh ap d (relative_cycle_wall_mul_nat E n) S
  have start : cycle a*(n:O)+a*a=a*(a*((n+1:ℕ):O)) := by
    rw [cycle,mul_assoc,←mul_add,cycle_nat_start_coeff E n]
  have last : cycle a*(n:O)+(a*a+a)=a*(a*((n+1:ℕ):O)+1) := by
    rw [←cycle_nat_end E (Nat.succ_pos n),Nat.cast_succ,mul_add_one,cycle,mul_add_one]
  change IsLh (rel1 a) (cycle a*(n:O)+a*a) (cycle a*(n:O)+(a*a+a)) at J
  rwa [start,last] at J

/-- No positive finite aligned base power can be the terminal
native μ. The special case m=1 is the old epsilon obstruction.
At any finite restart, the terminal block would carry a forbidden
row-two edge onto the relative hard-wall successor grid. -/
theorem native_mu_ne_aligned_power {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) {m : ℕ} (M : 0<m) :
    muVal R a≠scale a m := by
  intro eq
  let t := a*(m:O)
  let k := kappaVal R a
  let v := nuVal R a ((ω:O)^t)
  let c := a*t
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA E).pos
  have T : t<a*ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 m) ap
  have tL : Order.IsSuccLimit t := isSuccLimit_mul_left (NativeMuFirstLevel.eps_limit E ap)
    (by exact_mod_cast M)
  have P : (ω:O)^t=muVal R a := by
    have e := phase_power E m 0
    simpa only [phase,opow_zero,mul_one,add_zero,t,eq] using e.symm
  have old (γ : O) (g : γ<t) : nuWidth R a ((ω:O)^γ)=k*(γ+1) :=
    width_of_folded_power hR aA E (g.trans T)
      (((opow_lt_opow_iff_right one_lt_omega0).2 g).trans_eq P)
  have K := power_limit_grid_cut_exact hR aA E tL.bot_lt P.le
  let f := fun g : Set.Iio t=>nuWidth R a ((ω:O)^g.val)/k
  have F (g : Set.Iio t) : f g=g.val+1 := by
    unfold f
    rw [old _ g.2,Ordinal.mul_div_cancel _ kp.ne']
  have sup : (⨆ g,f g)=t := by
    refine le_antisymm (Ordinal.iSup_le fun g=>(F g).trans_le (tL.add_one_lt g.2).le) ?_
    apply le_of_forall_lt
    intro x h
    exact ((lt_add_one x).trans_eq (F ⟨x,h⟩).symm).trans_le (Ordinal.le_iSup f ⟨x,h⟩)
  have K' : 0<c ∧ a∣c ∧ liftChart R a v c∈blockJBar R a ((ω:O)^t) ∧
      ∀ γ<t, v+nuWidth R a ((ω:O)^γ)≤liftChart R a v c := by
    change 0<a*(⨆ g,f g) ∧ _ at K
    rw [sup] at K
    exact K
  obtain ⟨e,E1,E2,E3,E4,lo,hi⟩ :=
    terminal_power_component_cell_at hR aA E P K'.1 K'.2.2.1 K'.2.2.2
  have min := (relative_cycle_limit_cell E tL T).1
  have root : relRoot a c=c := by
    apply le_antisymm (rel1_le (relRoot_reaches a c))
    exact not_lt.1 (fun h=>min _ h (relRoot_reaches a c))
  rw [root] at E2
  obtain ⟨L,W⟩ := relative_aligned_wall E M
  have eE : e=a*(t+1) := E2.unique L
  rw [eE,←add_zero (a*(t+1)),lift_mul_add ap,kappaVal_zero hR,add_zero] at lo
  have inB : v+k*(t+1)∈blockJBar R a ((ω:O)^t) := by
    unfold blockJBar
    rw [if_neg (not_lt.2 P.ge)]
    exact ⟨le_self_add,lo⟩
  have vv := (nuVal_mem_nuSet hR a1 aA ai P.le).2.1
  have row := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai P.le).2
    ⟨inB,dvd_add vv (dvd_mul_right _ _)⟩
  refine power_wall_no_interior_successor_grid hR aA E P.le ?_ ?_ row
  · intro x _ low
    exact W x low _ (lt_add_one _)
  · intro γ g
    have gd := (opow_lt_opow_iff_right one_lt_omega0).1 g
    rw [old γ gd]
    exact ((Ordinal.isNormal_mul_right kp).strictMono ((tL.add_one_lt gd).trans (lt_add_one t)))

theorem next_phase_at_aligned {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) {m : ℕ} (M : 0<m)
    (H : scale a m≤muVal R a) :
    phase a m 1≤muVal R a := by
  have L := H.lt_of_ne (native_mu_ne_aligned_power hR aA E M).symm
  obtain ⟨d,_,D⟩ := muVal_exists_opow hR aA E
  have F : (ω:O)^(a*(m:O))=scale a m := by
    simpa only [phase,opow_zero,mul_one,add_zero] using (phase_power E m 0).symm
  have q : a*(m:O)<d := (opow_lt_opow_iff_right one_lt_omega0).1 (F.trans_lt (L.trans_eq D))
  rw [phase_power E m 1,D]
  exact opow_le_opow_right omega0_pos (Order.add_one_le_of_lt q)

#print axioms relative_aligned_wall
#print axioms native_mu_ne_aligned_power
#print axioms next_phase_at_aligned
end
end LogicUnity.CrossRepo.DotWilkenBridgeAlignedPhase
