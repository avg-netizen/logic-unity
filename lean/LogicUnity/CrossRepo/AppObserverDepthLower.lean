import LogicUnity.CrossRepo.AppLimitObserverWall
import Proofs.III25.PeriodCapacity

/-! A row whose period exponent exceeds its critical exponent
sits near the far edge of the next reverse-observer block.
The proof repeatedly applies the exact dyadic period-capacity bound. -/
namespace LogicUnity.CrossRepo.AppObserverDepthLower

open Proofs.III25 LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppDyadicOutputBound AppMovingObserver AppLimitObserverWall
open AppMovingRawLift AppFirstMovingCap AppDyadicBoundedPaths AppMixedSuffix AppRibbonCopy
open RawBLPWellFormed RawTransientClosure AppSourceSupply

private theorem descend_depth {H : Leveled} {n k s : ℕ} {w : LTerm} (kn : k<n) (sk : s≤k)
    (crit : sig H w<s) (first : FirstHit (2^n) (evalL n w) (2^k))
    (lo : 2^(k+1)-2^s ≤ 2^n-evalL n w) :
    2^(k+1)-2^(s-1) ≤ 2^n-evalL n w := by
  let N := (2:ℕ)^n
  let p := (2:ℕ)^k
  let a := evalL n w
  let b := (2:ℕ)^s
  let b0 := (2:ℕ)^(s-1)
  let d := N-a
  let M := (2:ℕ)^(n-s)
  let J := (2:ℕ)^(k+1-s)
  have spos : 0<s := Nat.zero_lt_of_lt crit
  have sn : s≤n := sk.trans kn.le
  have k1 : k+1≤n := Nat.succ_le_of_lt kn
  have nEq : N=M*b := by
    dsimp [N,M,b]
    rw [←pow_add]
    congr 1
    omega
  have jEq : 2*p=J*b := by
    dsimp [p,J,b]
    rw [Nat.mul_comm 2,←pow_succ,←pow_add]
    congr 1
    omega
  have bEq : b=2*b0 := by
    dsimp [b,b0]
    rw [Nat.mul_comm 2,←pow_succ]
    congr 1
    omega
  have bpos : 0<b := Nat.two_pow_pos s
  have Jpos : 0<J := Nat.two_pow_pos _
  have jLe : J≤M := Nat.pow_le_pow_right (by decide) (by omega)
  have ap : 0<a := (evalL_range n w).1
  have an : a≤N := (evalL_range n w).2
  have aN : a<N := by
    apply lt_of_le_of_ne an
    intro e
    exact (crit.trans_le sn).not_ge ((sig_zero H w n).mp e)
  rw [show 2^(k+1)=2*p by simp [p,pow_succ,Nat.mul_comm]] at lo ⊢
  change 2*p-b≤d at lo
  change 2*p-b0≤d
  by_contra! upper
  let e := d-(2*p-b)
  have eLo : 0<e := by
    by_contra! z
    have eq : d=2*p-b := by dsimp [e] at z;omega
    have ae : a=(M-J+1)*b := by
      rw [Nat.add_mul,Nat.one_mul,Nat.sub_mul,←nEq,←jEq]
      dsimp [d] at eq
      have add : d+a=N := Nat.sub_add_cancel an
      have Jb : J*b≤M*b := Nat.mul_le_mul_right _ jLe
      omega
    have dvd : b∣a := by rw [ae]; exact Nat.dvd_mul_left ..
    exact crit.not_ge ((sig_zero H w s).mp ((eval_dvd w sn).mp dvd))
  have el : e<b0 := by
    dsimp [e]
    have b_le_2p : b≤2*p := by rw [jEq]; exact Nat.le_mul_of_pos_left b Jpos
    omega
  have eb : e<b := by have : 0<b0 := Nat.two_pow_pos _;omega
  have ae : a=(M-J)*b+(b-e) := by
    rw [Nat.sub_mul,←nEq,←jEq]
    have h : d+a=N := Nat.sub_add_cancel an
    have b_le_2p : b≤2*p := by rw [jEq]; exact Nat.le_mul_of_pos_left b Jpos
    have p_le : 2*p≤N := by rw [nEq,jEq]; exact Nat.mul_le_mul_right _ jLe
    dsimp [e]
    omega
  have res : PositiveResidue b a=b-e := by
    unfold PositiveResidue
    have h : a-1=(b-e-1)+b*(M-J) := by
      rw [ae,Nat.mul_comm b (M-J)]
      omega
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨q,qle,small⟩ := exists_first_hit (show 0<b-e by omega) (show b-e<b by omega)
  have qe : q≤e := by omega
  have aDiv : a/b=M-J := by
    apply Nat.div_eq_of_lt_le
    · rw [ae]; exact Nat.le_add_right ..
    · rw [ae,Nat.add_mul,Nat.one_mul];omega
  have nDiv : N/b=M := by rw [nEq,Nat.mul_div_cancel _ bpos]
  obtain ⟨j,_,jEq',cap⟩ := dyadic_period_capacity s
    (pow_dvd_pow 2 sn) ap aN first (res.symm ▸ small)
  change j≤N/b-a/b at cap
  rw [nDiv,aDiv,show M-(M-J)=J by omega] at cap
  have exactP : J*b0=p := by
    dsimp [J,b0,p]
    rw [←pow_add]
    congr 1
    omega
  have lower : p≤J*e := by
    change 2^k≤J*e
    rw [jEq']
    exact Nat.mul_le_mul cap qe
  exact (not_lt_of_ge lower) (exactP ▸ Nat.mul_lt_mul_of_pos_left el Jpos)

/-- The entire open interval below 2^(k+1)-2^c is ruled out
for an active row of period 2^k and critical exponent c. -/
theorem observer_depth_capacity (H : Leveled) (w : LTerm) {k n : ℕ}
    (kn : k<n) (ck : sig H w≤k) (first : FirstHit (2^n) (evalL n w) (2^k)) :
    2^(k+1)-2^(sig H w)≤2^n-evalL n w := by
  let c := sig H w
  have ap := (evalL_range n w).1
  have aN : evalL n w<2^n := by
    apply lt_of_le_of_ne (evalL_range n w).2
    intro e
    exact (ck.trans_lt kn).not_ge ((sig_zero H w n).mp e)
  obtain ⟨q,fit,qhit⟩ := exists_first_hit ap aN
  have period : 2^k≤2^n-evalL n w := (firstHit_unique qhit first) ▸ fit
  have all (d : ℕ) (le : d≤k-c) :
      2^(k+1)-2^(k-d)≤2^n-evalL n w := by
    induction d with
    | zero =>
      rw [Nat.sub_zero,pow_succ,show 2^k*2-2^k=2^k by omega]
      exact period
    | succ d ih =>
      have nd : d≤k-c := by omega
      have gt : c<k-d := by omega
      have lb := descend_depth (H:=H) kn (Nat.sub_le _ _) gt first (ih nd)
      have e : k-d-1=k-(d+1) := by omega
      rwa [e] at lb
  have e : k-(k-c)=c := by omega
  simpa [e] using all (k-c) le_rfl

/-- A word's row at the image of its own critical point is
literally the terminal dyadic block. -/
theorem depth_at_own_critical_image (H : Leveled) (t : LTerm) :
    2^(action H t (sig H t))-evalL (action H t (sig H t)) t=2^(sig H t) := by
  let c := sig H t
  let n := action H t c
  have lt : c<n := action_moves H t
  have ap := (evalL_range n t).1
  have an := (evalL_range n t).2
  have act : evalL n t<2^n := lt_of_le_of_ne an (fun e => lt.not_ge ((sig_zero H t n).mp e))
  have dv := (eval_dvd t lt.le).mpr ((sig_zero H t c).mpr le_rfl)
  have near := terminal_observer_depth (period_at_image H t c) ap an le_rfl dv
    (Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos)
  rw [show 2^c-(2^c-1)=1 by have := Nat.two_pow_pos c;omega,(value_source _).first ap act] at near
  change 2^n-evalL n t=2^c
  change 2^n-(evalL n t+1)=2^c-1 at near
  have pos := Nat.two_pow_pos c
  omega

/-- A literal limit parent sits above a bridge with first-hit
period 2^v, where v is its penultimate pin. Two actual applications
lead to the exact dyadic depth 2^v. -/
theorem literal_limit_bridge_depth {H : Leveled} {B : ℕ} {P : Pat}
    (C : Chart H B P) (lim : Raw.case P=.limit) (positive : 0<B) :
    ∃ (u v : ℕ) (bridge endWord : Capped (canonicalAlgebra H)),
      u<v ∧ v=C.pins P.length ∧
      bridge.top=C.cap.top ∧ endWord.top=C.cap.top ∧
      Capped.Below bridge C.cap ∧ Capped.Below endWord bridge ∧
      depth endWord=2^v ∧ 2^(v+1)-2^u≤depth bridge ∧ depth bridge<depth C.cap := by
  obtain ⟨Y,a,e,a3,aY⟩ := limit_node C.valid lim
  subst P
  let A := canonicalAlgebra H
  let u := C.pins a
  let v := C.pins (Y.length+1)
  let W := C.cap.top
  obtain ⟨r,hr,row⟩ := C.rows.last C.last
  have eq : r=nodeRow a (Y.length+1) := by simpa using hr.symm
  subst r
  have actual : RowActs A C.cap.word
      ([0,1,2,a,Y.length+1,Y.length+2].map C.pins) 3 := by
    simpa [nodeRow,show a≠0 by omega,Nat.add_assoc] using row
  have ju : A.act C.cap.word (C.pins 0)=u := actual.2 0 (by simp)
  have jv : A.act C.cap.word (C.pins 1)=v := actual.2 1 (by simp)
  have jw : A.act C.cap.word (C.pins 2)=W := by
    have q : A.act C.cap.word (C.pins 2)=C.pins (Y.length+2) := actual.2 2 (by simp)
    simpa [W,C.top,Nat.add_assoc] using q
  obtain ⟨x,⟨_,xe⟩,l,lc,lx,ly⟩ := dyadic_shortens H (show 0<1 by decide) positive C.lined
  subst x
  let h := A.app C.cap.word l
  let z := A.app h h
  have hc : A.crit h=u := by change A.crit (A.app C.cap.word l)=u; rw [A.crit_app,lc,ju]
  have hu : A.act h u=v := by
    rw [←ju]
    change A.act (A.app C.cap.word l) (A.act C.cap.word (C.pins 0))=v
    rw [A.act_app,lx,jv]
  have hv : A.act h v=W := by
    rw [←jv]
    change A.act (A.app C.cap.word l) (A.act C.cap.word (C.pins 1))=W
    rw [A.act_app,ly,jw]
  have zc : A.crit z=v := by change A.crit (A.app h h)=v; rw [A.crit_app,hc,hu]
  have zv : A.act z v=W := by
    rw [←hu]
    change A.act (A.app h h) (A.act h u)=W
    rw [A.act_app,hu,hv]
  have uv : u<v := C.mono (by omega)
  have vw : v<W := by
    change C.pins (Y.length+1)<C.cap.top
    rw [C.top]
    exact C.mono (by simp)
  let mid : Capped A := ⟨W,h,hc.symm ▸ uv.trans vw⟩
  let dst : Capped A := ⟨W,z,zc.symm ▸ vw⟩
  have one : Capped.Below mid C.cap := Or.inr ⟨rfl,l,rfl⟩
  have two : Capped.Below dst mid := Or.inr ⟨rfl,h,rfl⟩
  have end_depth : depth dst=2^v := by
    have cp := depth_at_own_critical_image H (read z)
    rw [←canonical_critical_read,zc,←canonical_read_action,zv] at cp
    exact cp
  have mid_first : FirstHit (2^W) (evalL W (read h)) (2^v) := by
    have per := period_at_image H (read h) v
    rw [←canonical_read_action,hv] at per
    exact per
  have sign : sig H (read h)=u := (canonical_critical_read H h).symm.trans hc
  have mid_depth : 2^(v+1)-2^u≤depth mid := by
    change 2^(v+1)-2^u≤2^W-evalL W (read h)
    rw [←sign]
    exact observer_depth_capacity H (read h) vw (sign.symm ▸ uv.le) mid_first
  exact ⟨u,v,mid,dst,uv,by simp [v],rfl,rfl,one,two,end_depth,mid_depth,
    depth_lt_of_same_top rfl (.single one)⟩

#print axioms literal_limit_bridge_depth
#print axioms observer_depth_capacity

end LogicUnity.CrossRepo.AppObserverDepthLower
