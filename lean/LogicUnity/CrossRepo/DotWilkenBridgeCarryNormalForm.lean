import LogicUnity.CrossRepo.DotWilkenBridgeFiniteCarrySupply
import LogicUnity.CrossRepo.DotWilkenHeightCyclePower

namespace LogicUnity.CrossRepo.DotWilkenBridgeCarryNormalForm
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O rel1 admissible_epsilon rel1_between)
open DotWilkenHeight
open DotWilkenBridgeMarkedNativeCut (cutGrid native_marked_carry_at_restart)
open DotAnswerCoreWall (A native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open Wilken2021 (opow_logend tEnd_le logend lastSplit)

private theorem cycle_coefficient (a : O) (H : 1+a=a) (n : ℕ) :
    (a+1)*(n:O)+a=a*((n+1:ℕ):O) := by
  induction n with
  | zero => simp
  | succ n IH =>
    rw [Nat.cast_succ,mul_add_one,add_assoc,
      (show (a+1)+a=a+a by rw [add_assoc,H]),
      ←add_assoc,IH,←mul_add_one,←Nat.cast_succ]

/-- Before the first limit of finite restarts, the only strict
row-one connections between relative grid points are exactly
the carries at the moving critical coefficients. -/
theorem finite_restart_grid_carry_form {a i j : O} (ep : (ω:O)^a=a) (n : ℕ)
    (ij : i<j) (B : j≤(a+1)*(n:O)) (R : rel1 a (a*i) (a*j)) :
    ∃ m : ℕ, i=a*((m+1:ℕ):O) ∧ j=i+1 := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have a1 := (admissible_epsilon ep).1
  let d := a+1
  induction n generalizing i j with
  | zero =>
    rw [Nat.cast_zero,mul_zero] at B
    exact (ij.not_ge (B.trans zero_le)).elim
  | succ n IH =>
    let e := d*(n:O)
    have W : RnKappaIndex.Wall (rel1 a) (a*e) := by
      simpa only [d,e,mul_assoc] using relative_cycle_wall_mul_nat ep n
    have B' : j≤e+d := by simpa only [Nat.cast_succ,mul_add_one,d,e] using B
    by_cases hj : j≤e
    · exact IH ij hj R
    by_cases hi : i≤e
    · exact (W _ ((mul_le_mul_iff_right₀ ap).2 hi) _
        ((mul_lt_mul_iff_right₀ ap).2 (lt_of_not_ge hj)) R).elim
    let u := i-e
    let w := j-e
    have U : e+u=i := Ordinal.add_sub_cancel_of_le (lt_of_not_ge hi).le
    have V : e+w=j := Ordinal.add_sub_cancel_of_le (lt_of_not_ge hj).le
    have uv : u<w := (add_lt_add_iff_left e).1 (U.trans_lt (ij.trans_eq V.symm))
    have wb : w≤d := (add_le_add_iff_left e).1 (V.trans_le B')
    have T := (relative_grid_restart ap (dvd_mul_right a e) W (a*u) (a*w)).1.1
    have P : rel1 a (a*u) (a*w) := T (by rwa [←mul_add,←mul_add,U,V])
    have we : w=d := by
      by_contra N
      have W' : w≤a := Order.lt_add_one_iff.1 (wb.lt_of_ne N)
      exact (low_grid_is_minimum ep W' _ ((mul_lt_mul_iff_right₀ ap).2 uv) P)
    have ua : u≤a := Order.lt_add_one_iff.1 (uv.trans_eq we)
    have ue : u=a := by
      by_contra N
      have U' := ua.lt_of_ne N
      have Q := rel1_between ((mul_le_mul_iff_right₀ ap).2 U'.le)
        ((mul_le_mul_iff_right₀ ap).2 (we.symm ▸ (lt_add_one a).le)) P
      exact (low_grid_is_minimum ep le_rfl _ ((mul_lt_mul_iff_right₀ ap).2 U') Q)
    have E := cycle_coefficient a ((admissible_epsilon ep).2.2 1 a1) n
    refine ⟨n,?_,?_⟩
    · exact U.symm.trans ((congrArg (e+·) ue).trans E)
    · apply V.symm.trans
      rw [we]
      change e+(a+1)=i+1
      rw [←add_assoc,←ue,U]

theorem grid_carry_form_before_limit {a i j : O} (ep : (ω:O)^a=a)
    (ij : i<j) (B : j<a*ω) (R : rel1 a (a*i) (a*j)) :
    ∃ m : ℕ, i=a*((m+1:ℕ):O) ∧ j=i+1 := by
  have dp : 0<a+1 := zero_le.trans_lt (lt_add_one a)
  have C : j<(a+1)*ω := B.trans_le (mul_le_mul_left (lt_add_one a).le _)
  obtain ⟨n,E⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt dp.ne').1 C)
  have L : j<(a+1)*((n+1:ℕ):O) := by
    apply (Ordinal.lt_mul_iff_div_lt dp.ne').2
    rw [E,Nat.cast_succ]
    exact lt_add_one _
  exact finite_restart_grid_carry_form ep (n+1) ij L.le R

set_option pp.fullNames true in
#print axioms grid_carry_form_before_limit
theorem native_last_grid_below_limit_coefficient {R : Rows} (hR : presents (·≤2) false R)
    {α ξ j η0 : O} (aa : α<A) (ep : (ω:O)^α=α)
    (limit : Order.IsSuccLimit η0) (eta : η0≤α*ω)
    (small : muVal R α<(ω:O)^η0) (dom : ξ≤muVal R α)
    (J : nuVal R α ξ+kappaVal R α*j≤lh2 R (nuVal R α ξ)) :
    j < η0 := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let k := kappaVal R α
  rcases dom.lt_or_eq with nt|term
  · rcases eq_zero_or_pos ξ with rfl|pos
    · have eq := lh2_nuVal_zero hR a1 aa ai
      rw [nuVal_zero hR a1 aa ai] at eq
      rw [nuVal_zero hR a1 aa ai,eq] at J
      have jz : j=0 := nonpos_iff_eq_zero.1 ((mul_le_mul_iff_right₀ kp).1
        ((add_le_add_iff_left (kappaVal R α)).1 (by rw [mul_zero,add_zero]; exact J)))
      exact jz.symm ▸ limit.bot_lt
    · have W := opow_logend pos.ne'
      have E := tEnd_le pos.ne'
      change (lastSplit ξ).2≤ξ at E
      rw [←W] at E
      have B := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp
        (E.trans_lt (dom.trans_lt small))
      have cap := powerCap_first_cycles hR aa ep (B.trans_le eta) (E.trans_lt nt)
      have F := native_lh2_from_powerCap_at_exponent hR aa ep nt pos rfl cap
      rw [F] at J
      exact ((mul_le_mul_iff_right₀ kp).1 ((add_le_add_iff_left _).1 J)).trans_lt B
  · obtain ⟨η,_,E⟩ := muVal_exists_opow hR aa ep
    have B := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp
      (E.symm.trans_lt small)
    have T := terminalCap_first_cycles hR aa ep (B.trans_le eta) E.symm
    have B2 : η+2<η0 := by
      simpa only [add_assoc,one_add_one_eq_two] using limit.add_one_lt (limit.add_one_lt B)
    have vL := (nuVal_mem_nuSet hR a1 aa ai dom).1.2
    have TJ : lowerChart R α v (lhVal α)<α*η0 := by
      dsimp only [v]
      rw [term, E]
      exact T.trans ((mul_lt_mul_iff_right₀ p).2 B2)
    have block : lhVal α<liftChart R α v (α*η0) := by
      by_contra! r
      exact TJ.not_ge ((chart_adjunction hR aa ep vL).1 r)
    have eq : liftChart R α v (α*η0)=v+k*η0 := by
      rw [←add_zero (α*η0),lift_mul_add p,kappaVal_zero hR,add_zero]
    rw [eq] at block
    have l := (nuVal_le_lh2_le_lhVal hR a1 aa ai dom).2.1
    exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
      (J.trans_lt (l.trans_lt block)))

set_option pp.fullNames true in
#print axioms native_last_grid_below_limit_coefficient
/-- In one native ν-block, n disjoint strict grid-to-grid carries
force the power threshold ω^(a*n). This is a necessary native
witness bound; no arithmetic μ agreement is assumed. -/
theorem native_disjoint_grid_carries_force_finite_power {R : Rows}
    (hR : presents (·≤2) false R) {a ξ : O} (aA : a<A) (ep : (ω:O)^a=a)
    (μ : ξ≤muVal R a) {n : ℕ} (hn : 0<n) (x y : Fin n → O)
    (xp : ∀ i, 0 < x i) (xy : ∀ i, x i<y i) (gap : ∀ i j, i<j → y i<x j)
    (H2 : ∀ i, R 2 (nuVal R a ξ) (cutGrid R a ξ (y i)))
    (H1 : ∀ i, R 1 (cutGrid R a ξ (x i)) (cutGrid R a ξ (y i))) :
    (ω:O)^(a*(n:O))≤muVal R a := by
  by_contra! low
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have LIM : Order.IsSuccLimit (a*(n:O)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.cast_succ,mul_add_one]
    exact Ordinal.isSuccLimit_add _ (ep ▸ isSuccLimit_omega0_opow ap)
  have ba : a*(n:O)<a*ω := (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 n)
  have V := nuVal_mem_nuSet hR a1 aA ai μ
  have yb (i) : y i<a*(n:O) := by
    have B := (isLhK_two_lh2_of_mem_compI hR aA V.1).2 _ (H2 i)
    exact native_last_grid_below_limit_coefficient hR aA ep LIM ba.le low μ B
  have P (i) : ∃ m : ℕ, x i=a*((m+1:ℕ):O) ∧ y i=x i+1 := by
    have B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).1 (H2 i)
    have T := (native_grid_to_residual hR aA ep μ (i:=x i) (j:=y i) (s:=0) (xp i) kp
      (by simpa only [cutGrid,add_zero] using B.1)).1.1
      (by simpa only [cutGrid,add_zero] using H1 i)
    have D : rel1 a (a*x i) (a*y i) := by
      simpa only [RnCarlsonIncompressible.kIndex_zero,add_zero] using T
    exact grid_carry_form_before_limit ep (xy i) ((yb i).trans ba) D
  let f (i : Fin n) : ℕ := (P i).choose
  have fx (i) : x i=a*((f i+1:ℕ):O) := (P i).choose_spec.1
  have ub (i) : f i<n-1 := by
    have L := (xy i).trans (yb i)
    rw [fx i] at L
    have I := (mul_lt_mul_iff_right₀ ap).1 L
    have J : f i+1<n := by exact_mod_cast I
    omega
  have sm : StrictMono f := by
    intro i j ij
    have C := (xy i).trans (gap i j ij)
    rw [fx i,fx j] at C
    have D := (mul_lt_mul_iff_right₀ ap).1 C
    have E : f i+1<f j+1 := by exact_mod_cast D
    omega
  let g (i : Fin n) : Fin (n-1) := ⟨f i,ub i⟩
  have gi : Function.Injective g := by
    intro i j h
    exact sm.injective (congrArg Fin.val h)
  have X := Fintype.card_le_of_injective g gi
  simp only [Fintype.card_fin] at X
  omega

set_option pp.fullNames true in
#print axioms native_disjoint_grid_carries_force_finite_power
/-- The finite witness threshold is exact, including at a
terminal μ-block. The condition uses actual rows at every
pair, and is not a statement that the least host is known. -/
theorem native_finite_disjoint_carry_gate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) {n : ℕ} (hn : 0<n) :
    (ω:O)^(a*(n:O))≤muVal R a ↔ ∃ ξ≤muVal R a, ∃ x y : Fin n → O,
      (∀ i, 0 < x i ∧ x i<y i ∧
        R 2 (nuVal R a ξ) (cutGrid R a ξ (x i)) ∧
        R 2 (nuVal R a ξ) (cutGrid R a ξ (y i)) ∧
        R 1 (cutGrid R a ξ (x i)) (cutGrid R a ξ (y i))) ∧
      (∀ i j,i<j → y i<x j) := by
  constructor
  · intro h
    obtain ⟨a1,ai⟩ := admissible_epsilon ep
    have ap := zero_lt_one.trans a1
    have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
    let η : O := a*(n:O)
    let k := kappaVal R a
    have ηB : η<a*ω := (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 n)
    have ηL : Order.IsSuccLimit η := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      change Order.IsSuccLimit (a*((m+1:ℕ):O))
      rw [Nat.cast_succ,mul_add_one]
      exact Ordinal.isSuccLimit_add _ (ep ▸ isSuccLimit_omega0_opow ap)
    obtain ⟨ξ,μ,tip⟩ : ∃ ξ≤muVal R a, cutGrid R a ξ (η+1)∈blockJBar R a ξ := by
      rcases h.lt_or_eq with nt|t
      · let ξ : O := ω^(η+1)
        obtain ⟨e,_,E⟩ := muVal_exists_opow hR aA ep
        have l := (opow_lt_opow_iff_right one_lt_omega0).1 (nt.trans_eq E)
        have μ : ξ≤muVal R a := ((opow_le_opow_iff_right one_lt_omega0).2
          (Order.add_one_le_of_lt l)).trans_eq E.symm
        have C := powerCap_first_cycles hR aA ep ηB nt
        have I : powerWidthIdx R a η=η+1 := mul_left_cancel₀ ap.ne' C
        have W : nuWidth R a (ω^η)=k*(η+1) := by rw [←powerWidthIdx_mul hR aA ep nt,I]
        refine ⟨ξ,μ,?_⟩
        rcases μ.lt_or_eq with u|v
        · have N := successor_power_exact_width_nonterminal hR aA ep u
          have Y := nuWidth_endpoint hR aA ep u
          change nuWidth R a ξ=_ at N
          rw [N,W,←add_assoc] at Y
          rw [blockJBar,if_pos u,cutGrid]
          exact ⟨le_self_add,(lt_add_of_pos_right _ kp).trans_eq Y⟩
        · obtain ⟨r,_,R⟩ := successor_power_terminal_residue hR aA ep v
          rw [W] at R
          rw [blockJBar,if_neg v.not_lt,cutGrid]
          exact ⟨le_self_add,R.symm ▸ le_self_add⟩
      · let ξ : O := ω^η
        refine ⟨ξ,t.le,?_⟩
        let f := fun j : Set.Iio η => powerWidthIdx R a j.val
        have FF (j : Set.Iio η) : f j=j.val+1 :=
          mul_left_cancel₀ ap.ne' (powerCap_first_cycles hR aA ep (j.2.trans ηB)
            (((opow_lt_opow_iff_right one_lt_omega0).2 j.2).trans_eq t))
        have eq : limitPowerCut R a η=a*η := by
          unfold limitPowerCut
          congr 1
          change (⨆ j,f j)=η
          refine le_antisymm (Ordinal.iSup_le fun j => (FF j).trans_le (ηL.add_one_lt j.2).le) ?_
          apply le_of_forall_lt
          intro j jl
          exact ((lt_add_one j).trans_eq (FF ⟨j,jl⟩).symm).trans_le (Ordinal.le_iSup f ⟨j,jl⟩)
        obtain ⟨e,L,_,C,_⟩ := terminal_finite_tail_cut_bounds hR aA ep ηL 0
          (by simpa only [Nat.cast_zero,add_zero] using t)
        rw [eq] at L
        have E : e=a*(η+1) := by
          obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          have D := (relative_cycle_wall_mul_nat ep m)
          obtain ⟨_,K,_⟩ := relative_first_crossing_cell
            (show Order.IsSuccLimit a from ep ▸ isSuccLimit_omega0_opow ap)
          rw [ep] at K
          have F := relative_grid_restart_lh ap (dvd_mul_of_dvd_left (dvd_mul_right a _) _) D K
          have A : (a*(a+1))*(m:O)+a*a=a*η := by
            rw [mul_assoc,←mul_add,cycle_coefficient a (ai.2 1 a1) m]
            change a*(a*((m+1:ℕ):O))=a*(a*(n:O))
            rw [hm]
          rw [←add_assoc,A,←mul_add_one] at F
          exact (F.2 L.1).antisymm (L.2 F.1)
        rw [E] at C
        have Z : liftChart R a (nuVal R a ξ) (a*(η+1))=cutGrid R a ξ (η+1) := by
          rw [←add_zero (a*(η+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]; rfl
        have V := (nuVal_mem_nuSet hR a1 aA ai t.le).1.2
        have Q : liftChart R a (nuVal R a ξ) (a*(η+1))≤lhVal a :=
          (chart_adjunction hR aA ep V).2 (by simpa only [terminalCap,Nat.cast_zero,add_zero] using C)
        rw [blockJBar,if_neg t.not_lt]
        exact ⟨le_self_add,Z ▸ Q⟩
    have V := nuVal_mem_nuSet hR a1 aA ai μ
    let x (i : Fin n) : O := a*((i.val+1:ℕ):O)
    let y (i : Fin n) : O := x i+1
    refine ⟨ξ,μ,x,y,?_,?_⟩
    · intro i
      have ip : 0<x i := mul_pos ap (by exact_mod_cast (Nat.succ_pos i.val))
      have xy : x i<y i := lt_add_one _
      have b : x i≤η := (Ordinal.isNormal_mul_right ap).monotone
        (by exact_mod_cast (Nat.succ_le_of_lt i.isLt))
      have Y : cutGrid R a ξ (y i)≤cutGrid R a ξ (η+1) :=
        (add_le_add_iff_left _).2 ((mul_le_mul_iff_right₀ kp).2 (add_le_add_left b 1))
      have X : cutGrid R a ξ (x i)≤cutGrid R a ξ (y i) :=
        (add_le_add_iff_left _).2 ((mul_le_mul_iff_right₀ kp).2 xy.le)
      have ybar := DotWilkenBridgeNativeCellFold.bar_bounds tip le_self_add Y
      have xbar := DotWilkenBridgeNativeCellFold.bar_bounds ybar le_self_add X
      have R1 := (native_marked_carry_at_restart hR aA ep μ i.val ybar).1
      exact ⟨ip,xy,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).2
          ⟨xbar,dvd_add V.2.1 (dvd_mul_right _ _)⟩,
        (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).2
          ⟨ybar,dvd_add V.2.1 (dvd_mul_right _ _)⟩,R1⟩
    · intro i j ij
      have C : x i≤a*(j.val:O) := (Ordinal.isNormal_mul_right ap).monotone
        (by exact_mod_cast Nat.succ_le_of_lt ij)
      change x i+1<a*((j.val+1:ℕ):O)
      rw [Nat.cast_succ,mul_add_one]
      exact (add_le_add_left C 1).trans_lt ((add_lt_add_iff_left _).2 a1)
  · rintro ⟨ξ,hξ,x,y,F,G⟩
    exact native_disjoint_grid_carries_force_finite_power hR aA ep hξ hn x y
      (fun i => (F i).1) (fun i => (F i).2.1) G
      (fun i => (F i).2.2.2.1) (fun i => (F i).2.2.2.2)
set_option pp.fullNames true in
#print axioms native_finite_disjoint_carry_gate
end LogicUnity.CrossRepo.DotWilkenBridgeCarryNormalForm
