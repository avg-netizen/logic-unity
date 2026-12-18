import LogicUnity.CrossRepo.DotWilkenHeightCapCriterion
import LogicUnity.CrossRepo.DotWilkenHeightPowerRecurrence

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon answer_add_closed native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (IsLh Min1)
open Alexander313.Carlson (coreBound)
open RnCarlsonRecurrence (nat_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two)

theorem cap_finite_tail {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ : O} (aa : α<A) (ep : (ω:O)^α=α) (n : ℕ) (h : (ω:O)^(ζ+(n:O))<muVal rows α) :
    powerCap rows α (ζ+(n:O))=powerCap rows α ζ+α*(n:O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ,←add_assoc] at h ⊢
    have ht := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one (ζ+(n:O)))).trans h
    rw [powerCap_succ hR aa ep h,ih ht,mul_add_one,add_assoc]

private theorem terminal_limit_cut_bounds {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit ζ) (term : (ω:O)^ζ=muVal rows α) :
    let c := limitPowerCut rows α ζ
    ∃ e, IsLh (rel1 α) c e ∧ (∀ z≤e, ¬rel1 α z (e+1)) ∧
      e≤terminalCap rows α ζ ∧ terminalCap rows α ζ<e+α := by
  let c := limitPowerCut rows α ζ
  let q := (ω:O)^ζ
  let v := nuVal rows α q
  let l := liftChart rows α v
  let b := terminalCap rows α ζ
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have cut : 0<c ∧ α∣c ∧ l c∈blockJBar rows α q ∧
      ∀ γ<ζ, v+nuWidth rows α ((ω:O)^γ)≤l c :=
    power_limit_grid_cut_exact hR aa ep (pos_iff_ne_zero.2 lim.ne_bot) term.le
  obtain ⟨e,ce,R,W,eb,Lo,up⟩ := terminal_power_component_cell_at hR aa ep term cut.1 cut.2.2.1 cut.2.2.2
  have ⟨_,_,M⟩ := limitPowerCut_roots_cofinal hR aa ep lim term.le
  have root : relRoot α c=c := by
    apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
  change IsLh (rel1 α) (relRoot α c) e at R
  rw [root] at R
  refine ⟨e,R,W,eb,?_⟩
  have vL := (nuVal_mem_nuSet hR a1 aa ai term.le).1.2
  have G : e+α=α*(e/α+1) := by
    calc
      e+α = (α*(e/α)+e%α)+α := congrArg (·+α) (div_add_mod e α).symm
      _ = α*(e/α)+α := by
        rw [add_assoc]
        congr 1
        have mm := Ordinal.mod_lt e a0.ne'
        rw [←ep] at mm ⊢
        exact (Ordinal.isPrincipal_add_omega0_opow α).add_eq_right mm
      _ = _ := (mul_add_one _ _).symm
  by_contra! bad
  have K := (chart_adjunction hR aa ep vL).2 bad
  change liftChart rows α v (e+α)≤lhVal α at K
  rw [G,←add_zero (α*(e/α+1)),lift_mul_add a0,kappaVal_zero hR,add_zero] at K
  exact up.not_ge K

theorem terminal_finite_tail_cut_bounds {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit ζ) (n : ℕ) (term : (ω:O)^(ζ+(n:O))=muVal rows α) :
    let c := limitPowerCut rows α ζ
    ∃ e, IsLh (rel1 α) c e ∧ (∀ z≤e, ¬rel1 α z (e+1)) ∧
      e≤terminalCap rows α (ζ+(n:O)) ∧ terminalCap rows α (ζ+(n:O))<e+α*((n:O)+1) := by
  let c := limitPowerCut rows α ζ
  cases n with
  | zero => simpa using terminal_limit_cut_bounds hR aa ep lim (by simpa using term)
  | succ n =>
    simp only [Nat.cast_succ,←add_assoc] at term ⊢
    have eN : ζ≤ζ+(n:O) := le_self_add
    have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
      (lt_add_one (ζ+(n:O)))).trans_eq term
    have znt := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone eN).trans_lt nt
    obtain ⟨e,ce,R,W,inG,outG⟩ := native_power_limit_cap hR aa ep lim znt
    have ⟨_,_,M⟩ := limitPowerCut_roots_cofinal hR aa ep lim znt.le
    have root : relRoot α c=c := by
      apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
    change IsLh (rel1 α) (relRoot α c) e at R
    rw [root] at R
    have ⟨d,da,D⟩ := terminal_succ_cap hR aa ep term
    rw [cap_finite_tail hR aa ep n nt] at D
    have GG : e≤powerCap rows α ζ ∧ powerCap rows α ζ≤e+α := by
      by_cases g:∃ j,e=α*(j+1)
      · rw [inG g]; exact ⟨le_rfl,le_self_add⟩
      · rw [outG g]; exact ⟨le_self_add,le_rfl⟩
    refine ⟨e,R,W,?_,?_⟩
    · rw [D]; exact GG.1.trans (le_self_add.trans le_self_add)
    · rw [D]
      calc
        powerCap rows α ζ+α*(n:O)+d ≤ e+α+α*(n:O)+d := add_le_add_left (add_le_add_left GG.2 _) _
        _ < e+α+α*(n:O)+α := (add_lt_add_iff_left _).2 da
        _ = e+α*((n:O)+1+1) := by
          have fin : 1+(n:O)=(n:O)+1 := by rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,Nat.add_comm 1 n]
          calc
            _ = e+(α*(1+(n:O))+α) := by rw [mul_add,mul_one]; simp only [add_assoc]
            _ = _ := by simp only [fin,mul_add_one]

theorem relative_barrier_above_exact_cut {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ b e : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit ζ) (top : (ω:O)^ζ≤muVal rows α)
    (R : IsLh (rel1 α) (limitPowerCut rows α ζ) e)
    (M : Min1 (rel1 α) b) (I : Ordinal.lift.{1} (α*ζ)<relativeIndex α b) :
    e<b := by
  have r := limitPowerCut_index hR aa ep lim top fun γ g =>
    native_power_root_sandwich hR aa ep
      (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_le top)
  rw [←r] at I
  have lt : limitPowerCut rows α ζ<b := not_le.1 fun le=>
    I.not_ge (relativeIndex_monotone α le)
  by_contra! bad
  exact M _ lt (relative_first_between lt.le bad R.1)

theorem terminal_finite_cap_lt {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (n : ℕ)
    (term : (ω:O)^(n:O)=muVal rows α) : terminalCap rows α (n:O)<α*ω := by
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  cases n with
  | zero =>
    exfalso
    exact Ordinal.one_lt_omega0.not_ge ((omega0_le_muVal hR aa ep).trans_eq (by simpa using term.symm))
  | succ n =>
    simp only [Nat.cast_succ] at term ⊢
    have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one (n:O))).trans_eq term
    have D : powerCap rows α (n:O)=α*((n:O)+1) := by
      unfold powerCap powerWidthIdx
      rw [finite_power_width_law hR aa ep n nt,Ordinal.mul_div_cancel _ kp.ne']
    obtain ⟨d,da,K⟩ := terminal_succ_cap hR aa ep term
    rw [K,D]
    have N : (n:O)+1+1≤ω := by simpa only [Nat.cast_succ] using (Ordinal.natCast_lt_omega0 (n+1+1)).le
    exact ((add_lt_add_iff_left _).2 da).trans_le
      (by rw [←mul_add_one]; exact mul_le_mul_right N α)

/-- One sparse barrier per component suffices; no finite-tail comparison
or equality with the actual terminal cap is requested. -/
def SparseTerminalBarriers (rows : Rows) : Prop :=
  ∀ s<A, ∃ M<A, ∀ α≤s, (ω:O)^α=α → ∀ ζ, Order.IsSuccLimit ζ →
    ∀ n : ℕ, (ω:O)^(ζ+(n:O))=muVal rows α →
    ∃ b<M, Min1 (rel1 α) b ∧ Ordinal.lift.{1} (α*ζ)<relativeIndex α b

theorem answer_eq_iff_sparse_terminal_barriers {rows : Rows} (hR : presents (·≤2) false rows) :
    A=coreBound ↔ SparseTerminalBarriers rows := by
  rw [answer_eq_iff_bounded_terminal_caps hR]
  have oneA : (1:O)<A := by simpa using nat_lt_canonicalAnswer_two 1
  constructor
  · intro small s hs
    obtain ⟨M,MA,B⟩ := small s hs
    refine ⟨M+1,answer_add_closed MA oneA,?_⟩
    intro α as ep ζ lim n term
    have aa := as.trans_lt hs
    have top := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
      (show ζ≤ζ+(n:O) from le_self_add)).trans_eq term
    obtain ⟨e,R,W,lo,_⟩ := terminal_finite_tail_cut_bounds hR aa ep lim n term
    have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aa ep lim top
    have I := limitPowerCut_index hR aa ep lim top fun γ g =>
      native_power_root_sandwich hR aa ep
        (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_le top)
    refine ⟨e+1,?_,fun z zt=>W z (Order.le_of_lt_succ zt),?_⟩
    · exact ((Order.add_one_le_of_lt (lo.trans_lt (B α as ep _ term))).trans_lt (lt_add_one M))
    · rw [←I]
      exact relativeIndex_strict ((DotAnswerCoreWall.rel1_le R.1).trans_lt (lt_add_one e)) C
  · intro sparse s hs
    obtain ⟨M,MA,B⟩ := sparse s hs
    have swA := RnCoreBoundEpsilonClosure.canonicalAnswer_two_mul_lt hs omega_lt_canonicalAnswer_two
    refine ⟨M+s*ω+1,answer_add_closed (answer_add_closed MA swA) oneA,?_⟩
    intro α as ep η term
    have aa := as.trans_lt hs
    let ζ := (ω:O)*(η/ω)
    obtain ⟨n,nEq⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt η Ordinal.omega0_pos.ne')
    have eq : ζ+(n:O)=η := by
      change (ω:O)*(η/ω)+(n:O)=η
      rw [←nEq]
      exact Ordinal.div_add_mod _ _
    rw [←eq] at term ⊢
    rcases eq_zero_or_pos ζ with z|z
    · rw [z,zero_add] at term ⊢
      exact (terminal_finite_cap_lt hR aa ep n term).trans_le
        ((mul_le_mul_left as ω).trans (le_add_self.trans (lt_add_one _).le))
    · have lim : Order.IsSuccLimit ζ :=
        Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
          (pos_iff_ne_zero.2 (fun h=>z.ne' (by simp [ζ,h])))
      have top := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
        (show ζ≤ζ+(n:O) from le_self_add)).trans_eq term
      obtain ⟨e,R,_,_,U⟩ := terminal_finite_tail_cut_bounds hR aa ep lim n term
      obtain ⟨b,bM,mb,ib⟩ := B α as ep ζ lim n term
      have eM := (relative_barrier_above_exact_cut hR aa ep lim top R mb ib).trans bM
      have w : α*((n:O)+1)≤s*ω := by
        rw [←Nat.cast_succ]
        exact (mul_le_mul_left as _).trans (mul_le_mul_right (Ordinal.natCast_lt_omega0 _).le _)
      exact U.trans_le ((add_le_add eM.le w).trans (lt_add_one _).le)


/-- The sparse contract is already inhabited at the first infinite
limit part, independently of the finite tail of the terminal exponent. -/
theorem sparse_barrier_at_omega {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (top : (ω:O)^ω≤muVal rows α) :
    Min1 (rel1 α) (α*ω+1+1) ∧
      Ordinal.lift.{1} (α*ω)<relativeIndex α (α*ω+1+1) := by
  have ⟨a1,_⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let f := fun g : Set.Iio (ω:O) => powerWidthIdx rows α g.val
  have V (g : Set.Iio (ω:O)) : f g = g.val+1 := by
    have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g.2).trans_le top
    obtain ⟨n,E⟩ := Ordinal.lt_omega0.1 g.2
    change powerWidthIdx rows α g.val=_
    rw [E]
    unfold powerWidthIdx
    rw [finite_power_width_law hR aa ep n (E ▸ nt),Ordinal.mul_div_cancel _ kp.ne']
  have S : (⨆ g,f g)=ω := by
    refine le_antisymm (Ordinal.iSup_le fun g=>(V g).trans_le (Ordinal.isSuccLimit_omega0.add_one_lt g.2).le) ?_
    apply le_of_forall_lt
    intro x xl
    let g : Set.Iio (ω:O) := ⟨x,xl⟩
    exact ((lt_add_one x).trans_eq (V g).symm).trans_le (Ordinal.le_iSup f g)
  have E : limitPowerCut rows α ω=α*ω := congrArg (α*·) S
  have I := limitPowerCut_index hR aa ep Ordinal.isSuccLimit_omega0 top fun γ g =>
    native_power_root_sandwich hR aa ep
      (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_le top)
  rw [E] at I
  refine ⟨?_,?_⟩
  · intro z zl
    exact DotAnswerCoreWall.first_limit_wall a1 z (Order.le_of_lt_succ zl) _ (lt_add_one _)
  · rw [←I]
    exact relativeIndex_strict ((lt_add_one (α*ω)).trans (lt_add_one (α*ω+1)))
      (DotAnswerCoreWall.first_limit_minimal a0)

#print axioms terminal_finite_tail_cut_bounds
#print axioms relative_barrier_above_exact_cut
#print axioms answer_eq_iff_sparse_terminal_barriers
#print axioms sparse_barrier_at_omega
end LogicUnity.CrossRepo.DotWilkenHeight
