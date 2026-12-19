import LogicUnity.CrossRepo.DotWilkenBridgeGammaTracking
import LogicUnity.CrossRepo.HeightStopsTernaryVeblen
import LogicUnity.CrossRepo.DotWilkenBridgeLimitCarryGate
import LogicUnity.CrossRepo.DotWilkenHeightCommonOffset
import LogicUnity.CrossRepo.DotWilkenHeightCycleLimitNative

namespace LogicUnity.CrossRepo.DotWilkenBridgePureLimitTail
open Ordinal OriginalProblems.Patterns Proofs.N61
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold DotWilkenBridgeMarkedNativeCut
open RnKappaIndex (laws)

theorem no_grid_tail_before_finite_restart {a i j : O} (ep : (ω:O)^a=a) (n : ℕ)
    (ij : i<j) (bound : j≤(a+1)*(n:O)) :
    ¬ rel1 a (a*i) (a*j+1) := by
  let d := a+1
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  induction n generalizing i j with
  | zero =>
    rw [Nat.cast_zero,mul_zero] at bound
    exact fun _ => ij.not_ge (bound.trans zero_le)
  | succ n IH =>
    let e := d*(n:O)
    have wall : RnKappaIndex.Wall (rel1 a) (a*e) := by
      simpa only [e,d,mul_assoc] using relative_cycle_wall_mul_nat ep n
    have bound' : j≤e+d := by
      simpa only [Nat.cast_succ,mul_add_one,e,d] using bound
    intro H
    by_cases je : j≤e
    · exact IH ij je H
    by_cases ie : i≤e
    · exact wall _ ((mul_le_mul_iff_right₀ ap).2 ie) _
        (((mul_lt_mul_iff_right₀ ap).2 (lt_of_not_ge je)).trans (lt_add_one _)) H
    let u := i-e
    let v := j-e
    have Eu : e+u=i := Ordinal.add_sub_cancel_of_le (lt_of_not_ge ie).le
    have Ev : e+v=j := Ordinal.add_sub_cancel_of_le (lt_of_not_ge je).le
    have uv : u<v := (add_lt_add_iff_left e).1 (Eu.trans_lt (ij.trans_eq Ev.symm))
    have vD : v≤d := (add_le_add_iff_left e).1 (Ev.trans_le bound')
    have xeq : a*e+a*u=a*i := by rw [←mul_add,Eu]
    have yeq : a*e+(a*v+1)=a*j+1 := by rw [←add_assoc,←mul_add,Ev]
    have R := (relative_grid_restart ap (dvd_mul_right a e) wall (a*u) (a*v+1)).1.1
    have h : rel1 a (a*u) (a*v+1) := R (by rwa [xeq,yeq])
    rcases vD.lt_or_eq with l|hD
    · have m := low_grid_is_minimum ep (Order.lt_add_one_iff.1 l)
      exact m _ ((mul_lt_mul_iff_right₀ ap).2 uv)
        (DotAnswerCoreWall.rel1_between ((mul_le_mul_iff_right₀ ap).2 uv.le) le_self_add h)
    · rw [hD] at uv h
      exact first_relative_cycle_wall ep _ ((mul_le_mul_iff_right₀ ap).2 uv.le) _
        (lt_add_one _) h

theorem no_grid_tail_before_cycle_limit {a i j : O} (ep : (ω:O)^a=a)
    (ij : i<j) (bound : j<a*ω) :
    ¬ rel1 a (a*i) (a*j+1) := by
  have dp : 0<a+1 := zero_le.trans_lt (lt_add_one a)
  have J : j<(a+1)*ω := bound.trans_le (mul_le_mul_left (lt_add_one a).le _)
  have V := (Ordinal.lt_mul_iff_div_lt dp.ne').1 J
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 V
  have W : j<(a+1)*((n+1:ℕ):O) := by
    apply (Ordinal.lt_mul_iff_div_lt dp.ne').2
    rw [N,Nat.cast_succ]
    exact lt_add_one _
  exact no_grid_tail_before_finite_restart ep (n+1) ij W.le

/-- No choice of unmarked row-two targets in a low-μ block can
produce a row-one carry strictly past the second target. -/
theorem unmarked_tail_forces_limit_power {R : Rows} (hR : presents (·≤2) false R)
    {a ξ y z u : O} (aA : a<A) (ep : (ω:O)^a=a) (μ : ξ≤muVal R a)
    (hy : R 2 (nuVal R a ξ) y) (hz : R 2 (nuVal R a ξ) z)
    (vy : nuVal R a ξ<y) (yz : y<z) (zu : z<u) (hu : R 1 y u)
    (ub : u∈blockJBar R a ξ) :
    (ω:O)^(a*ω)≤muVal R a := by
  by_contra! h
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let v := nuVal R a ξ
  let k := kappaVal R a
  -- Row two forces both targets to be genuine grids inside this ν block.
  have Dy := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).1 hy
  have Dz := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).1 hz
  have Dv := (nuVal_mem_nuSet hR a1 aA ai μ).2.1
  have Yd : k∣y-v := (Ordinal.dvd_iff_mod_eq_zero).2
    ((rem_eq_zero_iff kp Dv vy.le).2 Dy.2)
  have Zd : k∣z-v := (Ordinal.dvd_iff_mod_eq_zero).2
    ((rem_eq_zero_iff kp Dv (vy.trans yz).le).2 Dz.2)
  obtain ⟨i,I⟩ := Yd
  obtain ⟨j,J⟩ := Zd
  have ey : v+k*i=y := (congrArg (v+·) I.symm).trans (Ordinal.add_sub_cancel_of_le vy.le)
  have ez : v+k*j=z := (congrArg (v+·) J.symm).trans (Ordinal.add_sub_cancel_of_le (vy.trans yz).le)
  have ip : 0 < i := by
    by_contra! z
    have iz := nonpos_iff_eq_zero.1 z
    exact vy.ne (by simpa only [iz,mul_zero,add_zero] using ey)
  have ij : i<j := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (ey.trans_lt (yz.trans_eq ez.symm)))
  have jL : j<a*ω := by
    have R := (isLhK_two_lh2_of_mem_compI hR aA (nuVal_mem_nuSet hR a1 aA ai μ).1).2 _ hz
    exact native_last_grid_below_first_cycle_limit hR aA ep h μ (ez.trans_le R)
  have z1b : v+k*j+1∈blockJBar R a ξ := by
    rw [ez]
    exact bar_bounds ub ((vy.trans yz).le.trans le_self_add) (Order.add_one_le_of_lt zu)
  have R1 : R 1 (v+k*i) (v+k*j+1) := by
    rw [ey,ez]
    exact (laws hR).between hu (yz.le.trans le_self_add) (Order.add_one_le_of_lt zu)
  have X := (native_grid_to_residual hR aA ep μ ip (native_kappa_gt_one hR aA ep) z1b).1.1 R1
  have k1 : kIndex (1:O)=1 := by simpa using kIndex_nat 1
  rw [k1] at X
  exact no_grid_tail_before_cycle_limit ep ij jL X

set_option pp.fullNames true in
#print axioms no_grid_tail_before_cycle_limit
set_option pp.fullNames true in
#print axioms unmarked_tail_forces_limit_power
/-- Pure comparative design of the limit test: the row-one tail
extends strictly past the second row-two target. The points are
not named in the four-point relation hypothesis. -/
theorem unmarked_tail_limit_gate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) :
    (ω:O)^(a*ω)≤muVal R a ↔ ∃ ξ≤muVal R a, ∃ y z u,
      nuVal R a ξ<y ∧ y<z ∧ z<u ∧
      R 2 (nuVal R a ξ) y ∧ R 2 (nuVal R a ξ) z ∧ R 1 y u ∧
      u∈blockJBar R a ξ := by
  constructor
  · intro h
    obtain ⟨a1,ai⟩ := admissible_epsilon ep
    have ap := zero_lt_one.trans a1
    have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
    let q := a*ω
    let ξ : O := ω^q
    let v := nuVal R a ξ
    let k := kappaVal R a
    let r := kappaVal R 1
    let y := cutGrid R a ξ q
    let z := cutGrid R a ξ (q+1)
    let u := z+r
    have oa := (a1.trans aA)
    have rk : r<k := kappaVal_strictMono hR a1 aA
    have rp : 0<r := (le_kappaVal hR oa).trans_lt' zero_lt_one
    have qp : 0<q := mul_pos ap omega0_pos
    have vy : v<y := lt_add_of_pos_right _ (mul_pos kp qp)
    have yz : y<z := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))
    have zu : z<u := lt_add_of_pos_right _ rp
    have H := nuVal_mem_nuSet hR a1 aA ai h
    have ub : u∈blockJBar R a ξ := by
      change v+k*(q+1)+r∈blockJBar R a ξ
      rcases h.lt_or_eq with nt|t
      · have C := powerCap_cycle_limit_exact hR aA ep nt
        have I : powerWidthIdx R a q=q+2 := mul_left_cancel₀ ap.ne' C
        have Y := nuWidth_endpoint hR aA ep nt
        rw [←powerWidthIdx_mul hR aA ep nt,I] at Y
        rw [show q+2=(q+1)+1 by rw [add_assoc,one_add_one_eq_two],mul_add_one,←add_assoc] at Y
        rw [blockJBar,if_pos nt]
        exact ⟨le_self_add.trans le_self_add,((add_lt_add_iff_left _).2 rk).trans_eq Y⟩
      · have C := (terminalCap_cycle_limit_exact_bounds hR aA ep t).1
        have V : liftChart R a v (a*(q+1)+1)=u := by
          rw [lift_mul_add a1]; rfl
        have W : liftChart R a v (a*(q+1)+1)≤lhVal a :=
          (chart_adjunction hR aA ep H.1.2).2 C
        rw [V] at W
        rw [blockJBar,if_neg t.not_lt]
        exact ⟨le_self_add.trans le_self_add,W⟩
    have rowY : R 2 v y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai h).2
      ⟨bar_bounds ub vy.le (yz.trans zu).le,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    have rowZ : R 2 v z := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai h).2
      ⟨bar_bounds ub (vy.trans yz).le zu.le,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    obtain ⟨_,LR,_⟩ := relative_first_cycle_limit_exact_lh ep
    simp only [relative_first_cycle_limit_ordinal ep] at LR
    have T := (native_grid_to_residual hR aA ep h qp rk ub).1.2
    have Q : R 1 y u := T (by rw [kIndex_kappaVal hR oa,mul_add_one]; exact LR.1)
    exact ⟨ξ,h,y,z,u,vy,yz,zu,rowY,rowZ,Q,ub⟩
  · rintro ⟨ξ,hξ,y,z,u,vy,yz,zu,hy,hz,hu,ub⟩
    exact unmarked_tail_forces_limit_power hR aA ep hξ hy hz vy yz zu hu ub

set_option pp.fullNames true in
#print axioms unmarked_tail_limit_gate
/-- No commitment about the fourth point's block is necessary:
the next ordinal after the second row-two target is still in
the same ν-block whenever the indicated carry occurs. -/
theorem unmarked_tail_stays_enough {R : Rows} (hR : presents (·≤2) false R)
    {a ξ y z u : O} (aA : a<A) (ep : (ω:O)^a=a) (μ : ξ≤muVal R a)
    (hy : R 2 (nuVal R a ξ) y) (hz : R 2 (nuVal R a ξ) z)
    (_yz : y<z) (zu : z<u) (hu : R 1 y u) :
    z+1∈blockJBar R a ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal R a
  have k1 := native_kappa_gt_one hR aA ep
  have kp : 0<k := zero_lt_one.trans k1
  have Y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).1 hy
  have Z := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).1 hz
  have vZ := in_bar_lower Z.1
  rcases μ.lt_or_eq with nt|t
  · have Next := (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt nt)).2.1
    have bound := Z.1
    rw [blockJBar,if_pos nt] at bound ⊢
    refine ⟨vZ.trans le_self_add,?_⟩
    apply (Order.add_one_le_of_lt bound.2).lt_of_ne
    intro eq
    obtain ⟨j,E⟩ := Z.2
    have H : ¬k∣z+1 := by
      rw [E]
      exact no_grid_between_successive kp (lt_add_one _) ((add_lt_add_iff_left _).2 k1)
    exact H (eq.symm ▸ Next)
  · rw [blockJBar,if_neg t.not_lt]
    refine ⟨vZ.trans le_self_add,?_⟩
    have yI : y∈CompI R a := (mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ,μ,Y.1⟩
    have Root := (kappaVal_spec hR aA).2.1
    have R1 := (laws hR).between Root.1 yI.1 yI.2
    exact (Order.add_one_le_of_lt zu).trans (Root.2 ((laws hR).trans R1 hu))

theorem pure_limit_tail_gate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) :
    (ω:O)^(a*ω)≤muVal R a ↔ ∃ ξ≤muVal R a, ∃ y z u,
      nuVal R a ξ<y ∧ y<z ∧ z<u ∧
      R 2 (nuVal R a ξ) y ∧ R 2 (nuVal R a ξ) z ∧ R 1 y u := by
  constructor
  · intro H
    obtain ⟨ξ,hξ,y,z,u,l,m,n,U,V,W,_⟩ := (unmarked_tail_limit_gate hR aA ep).1 H
    exact ⟨ξ,hξ,y,z,u,l,m,n,U,V,W⟩
  · rintro ⟨ξ,hξ,y,z,u,l,m,n,U,V,W⟩
    have Z := unmarked_tail_stays_enough hR aA ep hξ U V m n W
    have Q := (laws hR).between W (m.le.trans le_self_add) (Order.add_one_le_of_lt n)
    exact unmarked_tail_forces_limit_power hR aA ep hξ U V l m (lt_add_one z) Q Z

set_option pp.fullNames true in
#print axioms pure_limit_tail_gate
/-- A noninitial grid cannot supply a strict row-two edge when
the host has not reached the first cycle-limit power. -/
theorem low_mu_strict_grid_source_is_nu {R : Rows} (hR : presents (·≤2) false R)
    {a ξ x y : O} (aA : a<A) (ep : (ω:O)^a=a) (μ : ξ≤muVal R a)
    (low : muVal R a<(ω:O)^(a*ω)) (xb : x∈blockJBar R a ξ)
    (dx : kappaVal R a∣x) (xy : x<y) (r : R 2 x y) :
    x=nuVal R a ξ := by
  by_contra N
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let v := nuVal R a ξ
  let k := kappaVal R a
  have vx : v<x := (in_bar_lower xb).lt_of_ne (fun e => N e.symm)
  have H := nuVal_mem_nuSet hR a1 aA ai μ
  have Vx := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).2 ⟨xb,dx⟩
  have Vy := presented_row_trans hR (by decide) Vx r
  have Y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).1 Vy
  have dx' : k∣x-v := (Ordinal.dvd_iff_mod_eq_zero).2 ((rem_eq_zero_iff kp H.2.1 vx.le).2 dx)
  have dy' : k∣y-v := (Ordinal.dvd_iff_mod_eq_zero).2
    ((rem_eq_zero_iff kp H.2.1 (vx.trans xy).le).2 Y.2)
  obtain ⟨i,I⟩ := dx'
  obtain ⟨j,J⟩ := dy'
  have ex : v+k*i=x := (congrArg (v+·) I.symm).trans (Ordinal.add_sub_cancel_of_le vx.le)
  have ey : v+k*j=y := (congrArg (v+·) J.symm).trans (Ordinal.add_sub_cancel_of_le (vx.trans xy).le)
  have ip : 0 < i := by
    by_contra! Z
    have iz := nonpos_iff_eq_zero.1 Z
    exact vx.ne (by simpa only [iz,mul_zero,add_zero] using ex)
  have ij : i<j := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (ex.trans_lt (xy.trans_eq ey.symm)))
  have top := (isLhK_two_lh2_of_mem_compI hR aA H.1).2 _ Vy
  have jl := native_last_grid_below_first_cycle_limit hR aA ep low μ (ey.trans_le top)
  have T := (native_grid_to_residual hR aA ep μ (i:=i) (j:=j) (s:=0) ip kp
    (by rw [add_zero]; change v+k*j∈blockJBar R a ξ; rw [ey]; exact Y.1)).2.1
    (by rw [add_zero]; change R 2 (v+k*i) (v+k*j); rw [ex,ey]; exact r)
  have B : a*j≤(a*(a+1))*ω := by
    rw [mul_assoc]
    exact (mul_le_mul_iff_right₀ ap).2 (jl.le.trans (mul_le_mul_left (lt_add_one a).le _))
  exact no_relative_rowTwo_cycle_limit ep ((mul_lt_mul_iff_right₀ ap).2 ij) B T.2

/-- No prescribed ν index or marked coefficient remains. The only
extra condition beyond the literal four-point pattern is that
its source is a grid point of the indicated native component. -/
theorem grid_root_pure_limit_tail_gate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) :
    (ω:O)^(a*ω)≤muVal R a ↔ ∃ x∈CompI R a, kappaVal R a∣x ∧ ∃ y z u,
      x<y ∧ y<z ∧ z<u ∧ R 2 x y ∧ R 2 x z ∧ R 1 y u := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  constructor
  · intro H
    obtain ⟨ξ,hξ,y,z,u,l,m,n,U,V,W⟩ := (pure_limit_tail_gate hR aA ep).1 H
    have C := (nuVal_mem_nuSet hR a1 aA ai hξ)
    exact ⟨_,C.1,C.2.1,y,z,u,l,m,n,U,V,W⟩
  · rintro ⟨x,xC,dx,y,z,u,l,m,n,U,V,W⟩
    by_contra! low
    obtain ⟨ξ,hξ,xb⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 xC
    have E := low_mu_strict_grid_source_is_nu hR aA ep hξ low xb dx l U
    subst x
    exact low.not_ge ((pure_limit_tail_gate hR aA ep).2 ⟨ξ,hξ,y,z,u,l,m,n,U,V,W⟩)

set_option pp.fullNames true in
#print axioms grid_root_pure_limit_tail_gate
/-- A positive residual can never reach the next native κ-grid,
even if the receiver lies outside the original ν block. -/
theorem positive_residual_cannot_leave_cell {R : Rows}
    (hR : presents (·≤2) false R) {a q r y : O} (aA : a<A)
    (ep : (ω:O)^a=a) (rp : 0<r) (rk : r<kappaVal R a)
    (H : R 1 (kappaVal R a*q+r) y) :
    y<kappaVal R a*q+kappaVal R a := by
  let i := kIndex r
  have ia : i<a := (lt_kappaVal_iff_kIndex_lt hR aA).1 rk
  have iA := ia.trans aA
  have B : lhVal i<kappaVal R a := lhVal_lt_kappaVal_of_lt hR ia aA
  let d := lhVal i+1
  have dl : d≤kappaVal R a := Order.add_one_le_of_lt B
  have C := (kIndex_eq_iff_mem_compI hR iA).1 (rfl : kIndex r=i)
  have T := (kappaVal_spec hR iA).2.1
  have X := (laws hR).between T.1 C.1 C.2
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  by_contra! N
  have Y := (laws hR).between H
    ((add_le_add_iff_left _).2 (C.2.trans (lt_add_one _).le))
    (((add_le_add_iff_left _).2 dl).trans N)
  have Z := (smallInterval_recurrence hR a1 aA ai q r d rp
    (C.2.trans (lt_add_one _).le) dl).1.1 Y
  exact (lt_add_one (lhVal i)).not_ge (T.2 ((laws hR).trans X Z))

def PureTail (R : Rows) (x : O) : Prop :=
  ∃ y z u, x<y ∧ y<z ∧ z<u ∧ R 2 x y ∧ R 2 x z ∧ R 1 y u

/-- Any occurrence rooted at a nongrid point of a native epsilon
component has a strictly earlier occurrence, with exactly the
same four literal positive edges, inside the base residual. -/
theorem nongrid_pure_tail_reduces {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (aA : a<A) (ep : (ω:O)^a=a) (xC : x∈CompI R a)
    (nx : ¬kappaVal R a∣x) (H : PureTail R x) :
    ∃ t<x, PureTail R t := by
  let k := kappaVal R a
  let q := x/k
  let d := k*q
  let r := x%k
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have rk : r<k := Ordinal.mod_lt _ kp.ne'
  have rp : 0<r := pos_iff_ne_zero.2 (fun z => nx (Ordinal.dvd_iff_mod_eq_zero.2 z))
  have X : d+r=x := Ordinal.div_add_mod x k
  have q1 : 0<q := by
    by_contra! U
    have q0 := nonpos_iff_eq_zero.1 U
    have M : r=x := by simpa only [d,q0,mul_zero,zero_add] using X
    exact rk.not_ge (M.symm ▸ xC.1)
  have rd : r<x := rk.trans_le xC.1
  obtain ⟨y,z,u,xy,yz,zu,ry,rz,ru⟩ := H
  let s := y-d
  let t := z-d
  let w := u-d
  have dy : d≤y := le_self_add.trans (X.trans_le xy.le)
  have dz : d≤z := dy.trans yz.le
  have du : d≤u := dz.trans zu.le
  have Y : d+s=y := Ordinal.add_sub_cancel_of_le dy
  have Z : d+t=z := Ordinal.add_sub_cancel_of_le dz
  have U : d+w=u := Ordinal.add_sub_cancel_of_le du
  have rs : r<s := (add_lt_add_iff_left d).1 (X.trans_lt (xy.trans_eq Y.symm))
  have st : s<t := (add_lt_add_iff_left d).1 (Y.trans_lt (yz.trans_eq Z.symm))
  have tw : t<w := (add_lt_add_iff_left d).1 (Z.trans_lt (zu.trans_eq U.symm))
  have NB : y<d+k := positive_residual_cannot_leave_cell hR aA ep rp rk
    (X.symm ▸ RnSerialCalibration.rows2_rows1 hR ry)
  have sk : s<k := (add_lt_add_iff_left d).1 (Y.trans_lt NB)
  have NA : u<d+k := positive_residual_cannot_leave_cell hR aA ep (rp.trans rs) sk
    (Y.symm ▸ ru)
  have wk : w<k := (add_lt_add_iff_left d).1 (U.trans_lt NA)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have A := (smallInterval_recurrence hR a1 aA ai q r s rp rs.le sk.le).2.1 (by simpa only [←X,←Y,d,k] using ry)
  have B := (smallInterval_recurrence hR a1 aA ai q r t rp (rs.trans st).le (tw.trans wk).le).2.1
    (by simpa only [←X,←Z,d,k] using rz)
  have C := (smallInterval_recurrence hR a1 aA ai q s w (rp.trans rs) (st.trans tw).le wk.le).1.1
    (by simpa only [←Y,←U,d,k] using ru)
  exact ⟨r,rd,s,t,w,rs,st,tw,A,B,C⟩

/-- At the globally least source of the pure four-point pattern,
the grid restriction is automatic in every epsilon component
that contains the source. -/
theorem least_pure_tail_source_in_eps_component_is_grid {R : Rows}
    (hR : presents (·≤2) false R) {a x : O}
    (aA : a<A) (ep : (ω:O)^a=a) (xC : x∈CompI R a)
    (H : IsLeast {v | PureTail R v} x) : kappaVal R a∣x := by
  by_contra N
  obtain ⟨t,tx,T⟩ := nongrid_pure_tail_reduces hR aA ep xC N H.1
  exact tx.not_ge (H.2 T)

set_option pp.fullNames true in
#print axioms nongrid_pure_tail_reduces
set_option pp.fullNames true in
#print axioms least_pure_tail_source_in_eps_component_is_grid
/-- An epsilon host for the four-point tail is measured by its
native index, not by an absolute location of any witness. -/
def TailHost (R : Rows) (a : O) : Prop :=
  a<A ∧ (ω:O)^a=a ∧ ∃ x∈CompI R a, kappaVal R a∣x ∧ PureTail R x

theorem first_tail_host_exists_in_interval {R : Rows} (hR : presents (·≤2) false R) :
    ∃ a, IsLeast {a | TailHost R a} a ∧ Γ₀<a ∧ a≤nativeChainIndex 1 := by
  let b := nativeChainIndex 1
  have bA : b<A := nativeChainIndex_lt_A 1
  obtain ⟨_,E,G⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have L := NativeMuFirstLevel.nextEps_spec b
  have ep : (ω:O)^HeightStopsTerminalCaps.nextEps b=HeightStopsTerminalCaps.nextEps b := L.2.1
  have w : (ω:O)<HeightStopsTerminalCaps.nextEps b :=
    ((opow_one (ω:O)).symm.trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (Wilken2021.one_lt_of_eps ep))).trans_eq ep
  have bp : (0:O)<b := zero_lt_one.trans (Wilken2021.one_lt_of_eps E)
  have H : (ω:O)^(b*ω)≤muVal R b :=
    (((opow_lt_opow_iff_right one_lt_omega0).2
      ((Wilken2021.epsMult₁₉ ep).1 L.1 w)).trans_eq ep).le.trans G
  have M : TailHost R b := ⟨bA,E,(grid_root_pure_limit_tail_gate hR bA E).1 H⟩
  have ex : ({a | TailHost R a} : Set O).Nonempty := ⟨b,M⟩
  let a : O := sInf {a | TailHost R a}
  have aM : IsLeast {a | TailHost R a} a := isLeast_csInf ex
  have F := (grid_root_pure_limit_tail_gate hR aM.1.1 aM.1.2.1).2 aM.1.2.2
  have g : Γ₀<a := by
    by_contra! e
    have p := zero_lt_one.trans (Wilken2021.one_lt_of_eps aM.1.2.1)
    have N : a<(ω:O)^(a*ω) :=
      aM.1.2.1.symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2
        (by simpa only [mul_one] using (Ordinal.isNormal_mul_right p).strictMono one_lt_omega0))
    rcases e.lt_or_eq with ls|eq
    · have B := no_self_exceeding_below_gamma0 hR a ls aM.1.2.1
      exact (N.trans_le F).not_ge B
    · have K := DotWilkenBridgeGammaTracking.gamma_mu_exact hR
      rw [eq] at F
      change muVal R (Γ₀:O)=(Γ₀:O)*ω at K
      rw [K] at F
      have p := zero_lt_one.trans (Wilken2021.one_lt_of_eps RnGammaZero.omega0_opow_gamma0)
      have v := (Ordinal.isNormal_mul_right p).strictMono (natCast_lt_omega0 2)
      have s : (Γ₀:O)+1<(Γ₀:O)*ω := by
        have b : (Γ₀:O)+1<(Γ₀:O)*2 := by
          rw [Ordinal.mul_two]
          exact (add_lt_add_iff_left _).2 (Wilken2021.one_lt_of_eps RnGammaZero.omega0_opow_gamma0)
        exact b.trans v
      have Z := (opow_lt_opow_iff_right one_lt_omega0).2 s
      rw [opow_add_one,RnGammaZero.omega0_opow_gamma0] at Z
      exact Z.not_ge F
  exact ⟨a,aM,g,aM.2 M⟩

set_option pp.fullNames true in
#print axioms first_tail_host_exists_in_interval
end LogicUnity.CrossRepo.DotWilkenBridgePureLimitTail
