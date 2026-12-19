import LogicUnity.CrossRepo.DotWilkenBridgePureTailReflection
import LogicUnity.CrossRepo.DotWilkenHeightForkNormalization

namespace LogicUnity.CrossRepo.DotWilkenBridgeLeastPureTail
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence RnCarlsonRecurrence
open DotWilkenHeight
open RnKappaIndex (laws)
open DotWilkenBridgePureLimitTail DotWilkenBridgePureTailReflection
open RnSerialCalibration (rows2_rows1)
open Alexander313.Carlson (coreBound)
open Wilken2021 (opow_logend tEnd_le logend)

def Tail4 (R : Rows) (x y z u : O) : Prop :=
  x<y ∧ y<z ∧ z<u ∧ R 2 x y ∧ R 2 x z ∧ R 1 y u

def TailEnd (R : Rows) (u : O) : Prop := ∃ x y z, Tail4 R x y z u

/-- In a non-epsilon component the last-additive-term recurrence
translates the whole pattern below its original component root.
The least-top hypothesis is essential; this is not a statement
that non-epsilon components never contain the pattern. -/
theorem least_tail_component_is_epsilon {R : Rows} (hR : presents (·≤2) false R)
    {x y z u a : O} (aA : a<A) (f : Tail4 R x y z u)
    (M : IsLeast {u | TailEnd R u} u) (K : kappaVal R a≤x) (U : u≤lhVal a) :
    (ω:O)^a=a := by
  have kx : kappaVal R a<x := K.lt_of_ne (fun e =>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (e ▸ (kappaVal_spec hR aA).1) f.1 f.2.2.2.1)
  have ap : 0<a := by
    by_contra! e
    have a0 : a=0 := nonpos_iff_eq_zero.1 e
    rw [a0,lhVal_zero] at U
    exact ((f.1.trans (f.2.1.trans f.2.2.1))).not_ge (U.trans zero_le)
  obtain ⟨g,b,E,pow⟩ := exists_add_opow_last a ap
  by_contra! he
  have B : b<a := by
    have w := (Ordinal.right_le_opow b Ordinal.one_lt_omega0).trans pow
    refine w.lt_of_ne (fun n => he ?_)
    rw [←n]
    exact (pow.trans_eq n.symm).antisymm (Ordinal.right_le_opow b Ordinal.one_lt_omega0)
  have wall : lhVal a=kappaVal R a+lhVal b := by
    rw [E]; exact lhVal_add_opow hR (E ▸ aA)
  let k := kappaVal R a
  let r := x-k
  let s := y-k
  let t := z-k
  let w := u-k
  have X : k+r=x := Ordinal.add_sub_cancel_of_le kx.le
  have Y : k+s=y := Ordinal.add_sub_cancel_of_le (kx.trans f.1).le
  have Z : k+t=z := Ordinal.add_sub_cancel_of_le (kx.trans (f.1.trans f.2.1)).le
  have W : k+w=u := Ordinal.add_sub_cancel_of_le (kx.trans (f.1.trans (f.2.1.trans f.2.2.1))).le
  have rp : 0<r := by
    apply pos_iff_ne_zero.2
    intro h; exact kx.ne (by simpa only [h,add_zero] using X)
  have rs : r<s := (add_lt_add_iff_left k).1 (X.trans_lt (f.1.trans_eq Y.symm))
  have st : s<t := (add_lt_add_iff_left k).1 (Y.trans_lt (f.2.1.trans_eq Z.symm))
  have tw : t<w := (add_lt_add_iff_left k).1 (Z.trans_lt (f.2.2.1.trans_eq W.symm))
  have wB : w≤lhVal b := (add_le_add_iff_left k).1 (W.trans_le (U.trans_eq wall))
  have cmp (s t : O) (sp : 0<s) (st : s≤t) :=
    min1_shift_iff hR (kappaVal_spec hR aA).1 sp st
  have F1 := (cmp r s rp rs.le).2
  have F2 := (cmp r t rp (rs.trans st).le).2
  have F3 := (cmp s w (rp.trans rs) (st.trans tw).le).1
  rw [X,Y] at F1
  rw [X,Z] at F2
  rw [Y,W] at F3
  have T : TailEnd R w :=
    ⟨r,s,t,rs,st,tw,F1.1 f.2.2.2.1,F2.1 f.2.2.2.2.1,F3.1 f.2.2.2.2.2⟩
  exact ((wB.trans_lt (lhVal_lt_kappaVal_of_lt hR B aA)).trans
    (kx.trans (f.1.trans (f.2.1.trans f.2.2.1)))).not_ge (M.2 T)

/-- The small-cell reduction also lowers the fourth point, not
merely the first point of the pure tail. -/
theorem least_tail_source_grid {R : Rows} (hR : presents (·≤2) false R)
    {a x y z u : O} (aA : a<A) (ep : (ω:O)^a=a) (xC : x∈CompI R a)
    (H : Tail4 R x y z u) (M : IsLeast {v | TailEnd R v} u) : kappaVal R a∣x := by
  by_contra nx
  let k := kappaVal R a
  let q := x/k
  let d := k*q
  let r := x%k
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have rk : r<k := Ordinal.mod_lt _ kp.ne'
  have rp : 0<r := pos_iff_ne_zero.2 (fun z => nx (Ordinal.dvd_iff_mod_eq_zero.2 z))
  have X : d+r=x := Ordinal.div_add_mod x k
  obtain ⟨xy,yz,zu,ry,rz,ru⟩ := H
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
    (X.symm ▸ rows2_rows1 hR ry)
  have sk : s<k := (add_lt_add_iff_left d).1 (Y.trans_lt NB)
  have NA : u<d+k := positive_residual_cannot_leave_cell hR aA ep (rp.trans rs) sk
    (Y.symm ▸ ru)
  have wk : w<k := (add_lt_add_iff_left d).1 (U.trans_lt NA)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have F1 := (smallInterval_recurrence hR a1 aA ai q r s rp rs.le sk.le).2.1
    (by simpa only [←X,←Y,d,k] using ry)
  have F2 := (smallInterval_recurrence hR a1 aA ai q r t rp (rs.trans st).le (tw.trans wk).le).2.1
    (by simpa only [←X,←Z,d,k] using rz)
  have F3 := (smallInterval_recurrence hR a1 aA ai q s w (rp.trans rs) (st.trans tw).le wk.le).1.1
    (by simpa only [←Y,←U,d,k] using ru)
  exact (wk.trans_le (xC.1.trans (xy.trans (yz.trans zu)).le)).not_ge
    (M.2 ⟨r,s,t,rs,st,tw,F1,F2,F3⟩)

theorem least_tail_host_exact_native_mu {R : Rows} (hR : presents (·≤2) false R) :
    ∃ u, IsLeast {u | TailEnd R u} u ∧ ∃ a, IsLeast {a | TailHost R a} a ∧
      a<nativeChainIndex 1 ∧ muVal R a=(ω:O)^(a*ω) := by
  obtain ⟨x,y,z,u,xy,yz,zu,uB,U,V,W⟩ := pure_tail_strictly_below_first_native_three_chain_host hR
  have ne : ({u | TailEnd R u} : Set O).Nonempty := ⟨u,x,y,z,xy,yz,zu,U,V,W⟩
  let e : O := sInf {u | TailEnd R u}
  have M : IsLeast {u | TailEnd R u} e := isLeast_csInf ne
  obtain ⟨c,d,g,f⟩ := M.1
  have eB := (M.2 ⟨x,y,z,xy,yz,zu,U,V,W⟩).trans_lt uB
  have ce : c<e := f.1.trans (f.2.1.trans f.2.2.1)
  have bA : nativeChainIndex 1<A := nativeChainIndex_lt_A 1
  have κb := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
  have cc : c<coreBound := (ce.trans eB).trans
    (κb ▸ kappaVal_lt_coreBound hR bA)
  let a := kIndex c
  have aA : a<A := (kIndex_spec_of_lt_coreBound cc).1
  have cC : c∈CompI R a := (kIndex_eq_iff_mem_compI hR aA).1 rfl
  have Root := (kappaVal_spec hR aA).2.1
  have rc : R 1 (kappaVal R a) c := (laws hR).between Root.1 cC.1 cC.2
  have gd := rows2_rows1 hR f.2.2.2.1
  have re := (laws hR).trans ((laws hR).trans rc gd) f.2.2.2.2.2
  have eL : e≤lhVal a := Root.2 re
  have ep := least_tail_component_is_epsilon hR aA f M cC.1 eL
  have D := least_tail_source_grid hR aA ep cC f M
  have host : TailHost R a := ⟨aA,ep,c,cC,D,d,g,e,f⟩
  have μ := (grid_root_pure_limit_tail_gate hR aA ep).2 host.2.2
  have Ex : muVal R a=(ω:O)^(a*ω) := by
    refine le_antisymm ?_ μ
    by_contra! gt
    obtain ⟨x,y,z,u,xy,yz,zu,uK,U,V,W⟩ := strict_overshoot_reflects_pure_tail hR aA ep gt
    exact (uK.trans (cC.1.trans_lt ce)).not_ge (M.2 ⟨x,y,z,xy,yz,zu,U,V,W⟩)
  have ab : a<nativeChainIndex 1 := by
    by_contra! h
    have K : kappaVal R (nativeChainIndex 1)≤kappaVal R a := by
      rcases h.lt_or_eq with l|e
      · exact (kappaVal_strictMono hR l aA).le
      · rw [e]
    exact (ce.trans eB).not_ge (κb ▸ K.trans cC.1)
  refine ⟨e,M,a,⟨host,?_⟩,ab,Ex⟩
  intro j hj
  by_contra! ja
  have J := (grid_root_pure_limit_tail_gate hR hj.1 hj.2.1).2 hj.2.2
  obtain ⟨ξ,hξ,y,z,u,l,m,n,U,V,W,ub⟩ := (unmarked_tail_limit_gate hR hj.1 hj.2.1).1 J
  have O : TailEnd R u := ⟨_,y,z,l,m,n,U,V,W⟩
  have L := ((mem_compI_iff_exists_blockJBar hR (admissible_epsilon hj.2.1).1 hj.1
    (admissible_epsilon hj.2.1).2).2 ⟨ξ,hξ,ub⟩).2
  exact (M.2 O).not_gt ((L.trans_lt (lhVal_lt_kappaVal_of_lt hR ja aA)).trans
    (cC.1.trans_lt ce))

set_option pp.fullNames true in
#print axioms least_tail_component_is_epsilon
set_option pp.fullNames true in
#print axioms least_tail_source_grid
set_option pp.fullNames true in
#print axioms least_tail_host_exact_native_mu
/-- At the exact power cutoff, the tail cannot occur in an earlier
ν-block. Its second row-two target is at least the roof grid of
the terminal block, with a genuine further ordinal above it. -/
theorem exact_power_tail_lower {R : Rows} (hR : presents (·≤2) false R)
    {a x y z u : O} (aA : a<A) (ep : (ω:O)^a=a)
    (M : muVal R a=(ω:O)^(a*ω))
    (xC : x∈CompI R a) (dx : kappaVal R a∣x) (f : Tail4 R x y z u) :
    nuVal R a (muVal R a)+kappaVal R a*(a*ω+1)+1≤u := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have k1 := native_kappa_gt_one hR aA ep
  have kp := zero_lt_one.trans k1
  obtain ⟨ξ,hξ,X⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 xC
  let v := nuVal R a ξ
  let k := kappaVal R a
  let q := a*ω
  have V := nuVal_mem_nuSet hR a1 aA ai hξ
  have vx := DotWilkenBridgeNativeCellFold.in_bar_lower X
  have Rx := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).2 ⟨X,dx⟩
  have Ry := presented_row_trans hR (by decide) Rx f.2.2.2.1
  have Rz := presented_row_trans hR (by decide) Rx f.2.2.2.2.1
  have Y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).1 Ry
  have Z := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).1 Rz
  have Yd : k∣y-v := (Ordinal.dvd_iff_mod_eq_zero).2
    ((rem_eq_zero_iff kp V.2.1 (vx.trans f.1.le)).2 Y.2)
  have Zd : k∣z-v := (Ordinal.dvd_iff_mod_eq_zero).2
    ((rem_eq_zero_iff kp V.2.1 (vx.trans (f.1.trans f.2.1).le)).2 Z.2)
  obtain ⟨i,I⟩ := Yd
  obtain ⟨j,J⟩ := Zd
  have ey : v+k*i=y := (congrArg (v+·) I.symm).trans
    (Ordinal.add_sub_cancel_of_le (vx.trans f.1.le))
  have ez : v+k*j=z := (congrArg (v+·) J.symm).trans
    (Ordinal.add_sub_cancel_of_le (vx.trans (f.1.trans f.2.1).le))
  have ip : 0 < i := by
    by_contra! C
    have iz := nonpos_iff_eq_zero.1 C
    exact (vx.trans_lt f.1).ne (by simpa only [iz,mul_zero,add_zero] using ey)
  have ij : i<j := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (ey.trans_lt (f.2.1.trans_eq ez.symm)))
  have wb := unmarked_tail_stays_enough hR aA ep hξ Ry Rz f.2.1 f.2.2.1 f.2.2.2.2.2
  have Q : R 1 y (z+1) := (laws hR).between f.2.2.2.2.2
    (f.2.1.le.trans le_self_add) (Order.add_one_le_of_lt f.2.2.1)
  have B : rel1 a (a*i) (a*j+1) := by
    have ub : v+k*j+1∈blockJBar R a ξ := by rw [ez]; exact wb
    have T := (native_grid_to_residual hR aA ep hξ (i:=i) (j:=j) (s:=1) ip k1 ub).1.1
      (by change R 1 (v+k*i) (v+k*j+1); rw [ey,ez]; exact Q)
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1] at T
    exact T
  have Qj : q+1≤j := by
    by_contra! t
    have Jq : j≤q := Order.lt_add_one_iff.1 t
    rcases Jq.lt_or_eq with l|e
    · exact no_grid_tail_before_cycle_limit ep ij l B
    · rw [e] at ij B
      obtain ⟨R,_,_⟩ := relative_first_cycle_limit_exact_lh ep
      simp only [relative_first_cycle_limit_ordinal ep] at R
      exact R _ ((mul_lt_mul_iff_right₀ ap).2 ij)
        (DotAnswerCoreWall.rel1_between ((mul_le_mul_iff_right₀ ap).2 ij.le) le_self_add B)
  have ξeq : ξ=muVal R a := by
    by_contra N
    have nt := hξ.lt_of_ne N
    have Ez := (isLhK_two_lh2_of_mem_compI hR aA V.1).2 z Rz
    rcases eq_zero_or_pos ξ with rfl|p
    · rw [lh2_nuVal_zero hR a1 aA ai,←nuVal_zero hR a1 aA ai] at Ez
      exact (vx.trans_lt (f.1.trans f.2.1)).not_ge Ez
    · have E := (opow_logend p.ne').trans_le (tEnd_le p.ne')
      have R : (ω:O)^logend ξ<(ω:O)^q := (E.trans_lt nt).trans_eq M
      have l := (opow_lt_opow_iff_right one_lt_omega0).1 R
      have T := native_lh2_from_powerCap_at_exponent hR aA ep nt p rfl
        (powerCap_first_cycles hR aA ep l (E.trans_lt nt))
      rw [T] at Ez
      have jl := (mul_le_mul_iff_right₀ kp).1
        ((add_le_add_iff_left v).1 (ez.trans_le Ez))
      exact ((jl.trans_lt l).trans (lt_add_one q)).not_ge Qj
  have L : v+k*(q+1)≤z := ez ▸ ((add_le_add_iff_left v).2
    ((mul_le_mul_iff_right₀ kp).2 Qj))
  change nuVal R a (muVal R a)+k*(q+1)+1≤u
  rw [←ξeq]
  exact (add_le_add_left L 1).trans (Order.add_one_le_of_lt f.2.2.1)

set_option pp.fullNames true in
#print axioms exact_power_tail_lower
/-- The exact threshold is attained at the stated top, not just
somewhere in the terminal cell. -/
theorem exact_power_tail_attained {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (M : muVal R a=(ω:O)^(a*ω)) :
    TailEnd R (nuVal R a (muVal R a)+kappaVal R a*(a*ω+1)+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have k1 := native_kappa_gt_one hR aA ep
  have kp := zero_lt_one.trans k1
  have oa := a1.trans aA
  let q := a*ω
  let ξ : O := (ω:O)^q
  let v := nuVal R a ξ
  let k := kappaVal R a
  let y := v+k*q
  let z := v+k*(q+1)
  let u := z+1
  have K : kappaVal R 1=1 :=
    (kappaVal_le_of_kIndex_eq hR oa (by simpa using kIndex_nat 1)).antisymm (le_kappaVal hR oa)
  have t : ξ=muVal R a := M.symm
  have H := nuVal_mem_nuSet hR a1 aA ai t.le
  have qp : 0<q := mul_pos ap omega0_pos
  have vy : v<y := lt_add_of_pos_right _ (mul_pos kp qp)
  have yz : y<z := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))
  have zu : z<u := lt_add_one _
  have ub : u∈blockJBar R a ξ := by
    have C := (terminalCap_cycle_limit_exact_bounds hR aA ep t).1
    have V : liftChart R a v (a*(q+1)+1)=u := by rw [lift_mul_add a1,K]
    have W : liftChart R a v (a*(q+1)+1)≤lhVal a :=
      (chart_adjunction hR aA ep H.1.2).2 C
    rw [V] at W
    rw [blockJBar,if_neg t.not_lt]
    exact ⟨(vy.trans (yz.trans zu)).le,W⟩
  have Ry : R 2 v y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai t.le).2
    ⟨DotWilkenBridgeNativeCellFold.bar_bounds ub vy.le (yz.trans zu).le,dvd_add H.2.1 (dvd_mul_right _ _)⟩
  have Rz : R 2 v z := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai t.le).2
    ⟨DotWilkenBridgeNativeCellFold.bar_bounds ub (vy.trans yz).le zu.le,dvd_add H.2.1 (dvd_mul_right _ _)⟩
  obtain ⟨_,LR,_⟩ := relative_first_cycle_limit_exact_lh ep
  simp only [relative_first_cycle_limit_ordinal ep] at LR
  have B := (native_grid_to_residual hR aA ep t.le qp k1 ub).1.2
  have R : R 1 y u := B (by rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one]; exact LR.1)
  rw [M]
  exact ⟨v,y,z,vy,yz,zu,Ry,Rz,R⟩

/-- At the globally least pure tail, the ordinary κ index and the
first epsilon host coincide; its top is the explicit terminal
critical grid followed by one. The ordinal naming that host is
not asserted here. -/
theorem least_tail_absolute_value_at_first_host {R : Rows} (hR : presents (·≤2) false R) :
    ∃ a, IsLeast {a | TailHost R a} a ∧ a<nativeChainIndex 1 ∧
      muVal R a=a^ω ∧ IsLeast {u | TailEnd R u} (a*a^ω+a*(a*ω+1)+1) := by
  obtain ⟨u,U,a,H,aB,μ⟩ := least_tail_host_exact_native_mu hR
  have aA := H.1.1
  have ep := H.1.2.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aB.le ep
  have ap := zero_lt_one.trans (Wilken2021.one_lt_of_eps ep)
  have e : (ω:O)^(a*ω)=a^ω := (opow_mul _ _ _).trans (congrArg (·^ω) ep)
  have N := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR aA ep le_rfl
    (mul_pos ap omega0_pos) μ.ge
  rw [←μ,K] at N
  have N' := N.trans (congrArg (a*·) (μ.trans e))
  refine ⟨a,H,aB,μ.trans e,?_⟩
  obtain ⟨x,y,z,f⟩ := U.1
  have uB : u<nativeChainIndex 1 := by
    obtain ⟨p,q,r,s,lp,lq,lr,ls,A,B,C⟩ := pure_tail_strictly_below_first_native_three_chain_host hR
    exact (U.2 ⟨p,q,r,lp,lq,lr,A,B,C⟩).trans_lt ls
  have xu := f.1.trans (f.2.1.trans f.2.2.1)
  have cc : x<coreBound := (xu.trans uB).trans
    ((NativeMuFirstLevel.nativeChainIndex_one_data hR).1 ▸
      kappaVal_lt_coreBound hR (nativeChainIndex_lt_A 1))
  let b := kIndex x
  have bA := (kIndex_spec_of_lt_coreBound cc).1
  have xC : x∈CompI R b := (kIndex_eq_iff_mem_compI hR bA).1 rfl
  have Root := (kappaVal_spec hR bA).2.1
  have L := Root.2 ((laws hR).trans ((laws hR).trans
    ((laws hR).between Root.1 xC.1 xC.2) (rows2_rows1 hR f.2.2.2.1)) f.2.2.2.2.2)
  have epb := least_tail_component_is_epsilon hR bA f U xC.1 L
  have dx := least_tail_source_grid hR bA epb xC f U
  have Hb : TailHost R b := ⟨bA,epb,x,xC,dx,y,z,u,f⟩
  have le := H.2 Hb
  have B := exact_power_tail_attained hR aA ep μ
  have ub := U.2 B
  have E : b=a := by
    by_contra zn
    have lt : a<b := le.lt_of_ne (fun eq => zn eq.symm)
    have zB : nuVal R a (muVal R a)+kappaVal R a*(a*ω+1)+1≤lhVal a := by
      -- The actual constructed points are in one component, so this
      -- uses the terminal cap directly below, not unrelated witnesses.
      obtain ⟨a1,ai⟩ := admissible_epsilon ep
      let q := a*ω
      let v := nuVal R a (muVal R a)
      have C := (terminalCap_cycle_limit_exact_bounds hR aA ep μ.symm).1
      have VV : liftChart R a v (a*(q+1)+1)=v+kappaVal R a*(q+1)+1 := by
        rw [lift_mul_add a1]
        congr 1
        exact (kappaVal_le_of_kIndex_eq hR (a1.trans aA) (by simpa using kIndex_nat 1)).antisymm
          (le_kappaVal hR (a1.trans aA))
      exact VV ▸ (chart_adjunction hR aA ep
        (nuVal_mem_nuSet hR a1 aA ai le_rfl).1.2).2 (by simpa only [terminalCap,μ] using C)
    exact ((zB.trans_lt (lhVal_lt_kappaVal_of_lt hR lt bA)).trans_le xC.1).not_ge
      (xu.le.trans ub)
  have X := exact_power_tail_lower hR aA ep μ (E ▸ xC) (E ▸ dx) f
  have Eq := ub.antisymm X
  rw [N',K] at Eq
  exact Eq ▸ U

set_option pp.fullNames true in
#print axioms exact_power_tail_attained
set_option pp.fullNames true in
#print axioms least_tail_absolute_value_at_first_host
end LogicUnity.CrossRepo.DotWilkenBridgeLeastPureTail
