import LogicUnity.CrossRepo.AppMovingObserverBarrier
import Proofs.III25.MaximalRows

/-! Exact observers along *moving* table levels. A fixed level loses
the transported orbit, but application transports a finite observer
strictly when the observation level moves by the actual action. -/
namespace LogicUnity.CrossRepo.AppMovingObserver

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open AppDyadicOutputBound AppMovingObserverBarrier

theorem evalL_residue {k n : ℕ} (le : k≤n) (w : LTerm) :
    PositiveResidue (2^k) (evalL n w)=evalL k w := by
  induction le with
  | refl => exact positiveResidue_identity (evalL_range k w).1 (evalL_range k w).2
  | @step n kn ih =>
    rw [←ih,←evalL_proj n w]
    simp only [PositiveResidue,Nat.add_sub_cancel,Nat.mod_mod_of_dvd _
      (pow_dvd_pow 2 kn)]

private theorem period_power {n a p : ℕ} (apos : 0<a) (ale : a≤2^n)
    (hit : FirstHit (2^n) a p) : ∃ r≤n, p=2^r :=
  (Nat.dvd_prime_pow Nat.prime_two).mp
    ((topColumn_iff_periods_dvd (2^n)).mp (dyadic_top n) _ _ apos ale hit)

theorem period_at_level (H : Leveled) (t : LTerm) {k n : ℕ}
    (hi : n≤action H t k) (earlier : ∀ j<k, action H t j<n) :
    FirstHit (2^n) (evalL n t) (2^k) := by
  obtain ⟨ap,an⟩ := evalL_range n t
  obtain ⟨p,hp⟩ := firstHit_any_row ap an
  have dv := (action_zero hp k).mp ((sig_zero H _ n).mpr hi)
  obtain ⟨r,rk,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have fit : k≤r := by
    by_contra! bad
    have z : evalL n (.dot t (dyadic r))=2^n := (action_zero hp r).mpr (eq ▸ dvd_rfl)
    exact (earlier r bad).not_ge ((sig_zero H _ n).mp z)
  have same := le_antisymm rk fit
  simpa only [eq,same] using hp

theorem period_at_image (H : Leveled) (t : LTerm) (k : ℕ) :
    FirstHit (2^(action H t k)) (evalL (action H t k) t) (2^k) :=
  period_at_level H t le_rfl (fun _ lt => action_mono H t lt)

theorem min_period_until_image (H : Leveled) (t : LTerm) {n : ℕ}
    (lo : sig H t≤n) (hi : n≤action H t (sig H t)) :
    FirstHit (2^n) (evalL n t) (2^(sig H t)) :=
  period_at_level H t hi (fun _ lt => (action_fix H t lt).trans_lt (lt_of_lt_of_le lt lo))

noncomputable def observer (H : Leveled) (t : LTerm) (k x : ℕ) : ℕ :=
  value (2^(action H t k)) (evalL (action H t k) t) x

private theorem reduce_row {n k a b : ℕ} (hit : FirstHit (2^n) a (2^k))
    (ap : 0<a) (an : a≤2^n) (bp : 0<b) (bn : b≤2^n) :
    value (2^n) a b=value (2^n) a (PositiveResidue (2^k) b) := by
  by_cases top : a=2^n
  · subst a
    have eq := firstHit_unique hit (firstHit_top_row (Nat.two_pow_pos n))
    rw [eq,positiveResidue_identity bp bn]
  · exact (value_source _).period_mod ap (lt_of_le_of_ne an top)
      hit.1 hit.2.2.1 bp bn

theorem observe_app (H : Leveled) (t w : LTerm) (k : ℕ) :
    evalL (action H t k) (.dot t w)=observer H t k (evalL k w) := by
  let n := action H t k
  have le : k≤n := AppSourceSupply.le_act (canonicalAlgebra H) (Quotient.mk termSetoid t) k
  change value (2^n) (evalL n t) (evalL n w)=value (2^n) (evalL n t) (evalL k w)
  rw [reduce_row (period_at_image H t k) (evalL_range n t).1 (evalL_range n t).2
    (evalL_range n w).1 (evalL_range n w).2,evalL_residue le]

theorem observer_increases (H : Leveled) (t : LTerm) (k : ℕ)
    {x y : ℕ} (xp : 0<x) (lt : x<y) (bound : y≤2^k) :
    observer H t k x < observer H t k y := by
  let n := action H t k
  obtain ⟨ap,an⟩ := evalL_range n t
  by_cases e : evalL n t=2^n
  · have hp : FirstHit (2^n) (2^n) (2^k) := e ▸ period_at_image H t k
    have eq := firstHit_unique hp (firstHit_top_row (Nat.two_pow_pos n))
    have yn := bound.trans eq.le
    have xn := lt.le.trans yn
    change value (2^n) (evalL n t) x < value (2^n) (evalL n t) y
    rwa [e,(value_source _).top xp xn,(value_source _).top (xp.trans lt) yn]
  · have h := trace_growth ap (lt_of_le_of_ne an e) (period_at_image H t k) xp lt.le bound
    change value (2^n) (evalL n t) x < value (2^n) (evalL n t) y
    omega

theorem observer_top (H : Leveled) (t : LTerm) (k : ℕ) :
    observer H t k (2^k)=2^(action H t k) :=
  (period_at_image H t k).2.2.1

/-- Moving the observer by the actual action preserves (and reflects)
finite comparisons of words transported by application. -/
theorem observe_app_lt_iff (H : Leveled) (t w v : LTerm) (k : ℕ) :
    evalL (action H t k) (.dot t w)<evalL (action H t k) (.dot t v) ↔
    evalL k w<evalL k v := by
  rw [observe_app,observe_app]
  constructor
  · intro h
    by_contra! rev
    rcases eq_or_lt_of_le rev with e|lt
    · rw [e] at h
      exact (lt_irrefl _) h
    · exact h.not_ge (observer_increases H t k (evalL_range k v).1 lt (evalL_range k w).2).le
  · exact fun h => observer_increases H t k (evalL_range k w).1 h (evalL_range k v).2

theorem canonical_eval_app (H : Leveled) (t w : Canonical) (n : ℕ) :
    evalL n (read ((canonicalAlgebra H).app t w)) =
      evalL n (.dot (read t) (read w)) := by
  refine Quotient.inductionOn₂ t w ?_
  intro a b
  change evalL n (read (Quotient.mk termSetoid (.dot a b))) =
    evalL n (.dot (read (Quotient.mk termSetoid a)) (read (Quotient.mk termSetoid b)))
  rw [read_mk,dot_congr (read_mk a) (read_mk b) n]

theorem canonical_read_action (H : Leveled) (t : Canonical) (k : ℕ) :
    (canonicalAlgebra H).act t k=action H (read t) k := by
  refine Quotient.inductionOn t ?_
  intro a
  change action H a k=action H (read (Quotient.mk termSetoid a)) k
  exact sig_congr H (fun n => (dot_congr (read_mk a) (fun _ => rfl) n).symm)

theorem transported_comparison (H : Leveled) (t w v : Canonical) (k : ℕ) :
    evalL ((canonicalAlgebra H).act t k) (read ((canonicalAlgebra H).app t w)) <
      evalL ((canonicalAlgebra H).act t k) (read ((canonicalAlgebra H).app t v)) ↔
    evalL k (read w) < evalL k (read v) := by
  rw [canonical_read_action,canonical_eval_app,canonical_eval_app,observe_app_lt_iff]

/-- The increasing observer block is also an embedding of the
literal smaller multiplication table. -/
theorem row_block_mul {n k a : ℕ} (hit : FirstHit (2^n) a (2^k))
    (ap : 0<a) (an : a≤2^n)
    {x y : ℕ} (xp : 0<x) (xk : x≤2^k) (yp : 0<y) (yk : y≤2^k) :
    value (2^n) a (value (2^k) x y) =
      value (2^n) (value (2^n) a x) (value (2^n) a y) := by
  have le : k≤n := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hit.2.1
  have xn := xk.trans hit.2.1
  have yn := yk.trans hit.2.1
  have bd := value_range xp xn yp yn
  have proj := dyadic_projection k (pow_dvd_pow 2 le) x y xp xn yp yn
  rw [positiveResidue_identity xp xk,positiveResidue_identity yp yk] at proj
  rw [←proj,←reduce_row hit ap an bd.1 bd.2.1]
  exact dyadic_left_distrib n ap an xp xn yp yn

/-- If the translating row is divisible by 2^s, its moving observer
preserves every reverse-depth coordinate strictly below 2^s exactly.
This includes the whole observer at the critical cap (s=k). -/
theorem terminal_observer_depth {n k s a d : ℕ}
    (hit : FirstHit (2^n) a (2^k)) (ap : 0<a) (an : a≤2^n)
    (sk : s≤k) (div : 2^s ∣ a) (ds : d<2^s) :
    2^n-value (2^n) a (2^k-d)=d := by
  let p := (2:ℕ)^k
  let N := (2:ℕ)^n
  let b := (2:ℕ)^s
  have bk : b≤p := Nat.pow_le_pow_right (by decide) sk
  change d<b at ds
  by_cases top : a=N
  · subst a
    have eq := firstHit_unique hit (firstHit_top_row (Nat.two_pow_pos n))
    change 2^n-value (2^n) (2^n) (2^k-d)=d
    rw [eq,(value_source _).top (by omega) (Nat.sub_le ..)]
    omega
  have atN : a<N := lt_of_le_of_ne an top
  have cap : p≤N := hit.2.1
  have sN : s≤n := sk.trans ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap)
  let F (j : ℕ) := value N a j
  have step (j : ℕ) (jp : 0<j) (jl : j<p) (near : p-j<b) :
      F (j+1)=F j+1 := by
    obtain ⟨q,small,hq⟩ := exists_first_hit jp jl
    have qb : q<b := by omega
    have qp : q≤p := by omega
    have nF : F j<N := hit.2.2.2 j jp jl
    have pF : 0<F j := (value_range ap an jp (jl.le.trans cap)).1
    obtain ⟨r,hr⟩ := firstHit_any_row pF nF.le
    have rdiv : r∣F q :=
      (hit_iff_dvd pF nF.le hr (value_range ap an hq.1 (qp.trans cap)).1
        (value_range ap an hq.1 (qp.trans cap)).2.1).mp (by
          change value N (value N a j) (value N a q)=N
          rw [←row_block_mul hit ap an jp jl.le hq.1 qp,hq.2.2.1,hit.2.2.1])
    have proj : PositiveResidue b (F q)=q := by
      change PositiveResidue (2^s) (value (2^n) a q)=_
      have pr := dyadic_projection s (pow_dvd_pow 2 sN) a q ap an hq.1 (qp.trans cap)
      rw [(positiveResidue_top_iff (Nat.two_pow_pos s) ap).mpr div,
        positiveResidue_identity hq.1 qb.le,(value_source _).top hq.1 qb.le] at pr
      exact pr
    obtain ⟨t,_,er⟩ := period_power pF nF.le hr
    obtain ⟨l,_,eq⟩ := period_power jp jl.le hq
    have ls : l<s := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (eq ▸ qb)
    have tl : t≤l := by
      by_contra! no
      have sub : 2^(l+1)∣F q := (pow_dvd_pow 2 no).trans (er ▸ rdiv)
      have div' := (residue_dvd_iff (Nat.two_pow_pos s)
        (value_range ap an hq.1 (qp.trans cap)).1 (pow_dvd_pow 2 ls)).mpr sub
      have eq' := proj ▸ div'
      exact (Nat.not_lt_of_ge (Nat.le_of_dvd hq.1 eq')) (eq.symm ▸
        Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self l))
    have rdv : r∣a := er.symm ▸ (pow_dvd_pow 2 (tl.trans ls.le)).trans div
    have next := (hits_first_iff_dvd pF nF hr (show 0<a+1 by omega)
      (show a+1≤N by omega)).mpr (by simpa using rdv)
    exact ((value_source N).next ap atN jp (jl.trans_le cap)).trans next
  change N-F (p-d)=d
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    have h : F p=N := hit.2.2.1
    rw [h,Nat.sub_self]
  | succ d ih =>
    have h := ih (by omega)
    have e := step (p-(d+1)) (by omega) (by omega) (by omega)
    have e' : p-(d+1)+1=p-d := by omega
    rw [e'] at e
    have range := (value_range ap an (show 0<p-(d+1) by omega)
      ((Nat.sub_le p (d+1)).trans cap)).2.1
    change F (p-(d+1))≤N at range
    have range' : F (p-d)≤N := (value_range ap an (show 0<p-d by omega)
      ((Nat.sub_le p d).trans cap)).2.1
    omega

theorem canonical_critical_read (H : Leveled) (t : Canonical) :
    (canonicalAlgebra H).crit t = sig H (read t) := by
  refine Quotient.inductionOn t ?_
  intro a
  change sig H a = sig H (read (Quotient.mk termSetoid a))
  exact sig_congr H (fun n => (read_mk a n).symm)

theorem reverse_observer_critical_cap (H : Leveled) (t w : LTerm) :
    let k := sig H t
    let n := action H t k
    2^n-evalL n (.dot t w)=2^k-evalL k w := by
  intro k n
  let d := 2^k-evalL k w
  have wr := evalL_range k w
  have ds : d<2^k := by dsimp [d];omega
  have fit : k≤n := AppSourceSupply.le_act (canonicalAlgebra H) (Quotient.mk termSetoid t) k
  have div : 2^k∣evalL n t := (eval_dvd t fit).mpr ((sig_zero H t k).mpr le_rfl)
  have e := terminal_observer_depth (period_at_image H t k) (evalL_range n t).1
    (evalL_range n t).2 le_rfl div ds
  change 2^n-evalL n (.dot t w)=d
  rw [observe_app,show evalL k w=2^k-d by dsimp [d];omega]
  exact e

/-- Along the first moving cap the reverse-observer key is preserved
exactly, not just monotonically. Words at that cap can therefore
share one well-founded numerical observer along the moving system. -/
theorem reverse_key_at_critical_transport (H : Leveled) (t w : Canonical) :
    let k := (canonicalAlgebra H).crit t
    let n := (canonicalAlgebra H).act t k
    2^n-evalL n (read ((canonicalAlgebra H).app t w))=2^k-evalL k (read w) := by
  dsimp
  rw [canonical_critical_read,canonical_read_action,canonical_eval_app]
  exact reverse_observer_critical_cap H (read t) (read w)

/-- The suffix row at dyadic reverse depth 2^s is maximal in
every larger dyadic table. -/
theorem dyadic_suffix {s k : ℕ} (lt : s<k) :
    FirstHit (2^k) (2^k-2^s) (2^s) := by
  let N := (2:ℕ)^k
  let p := (2:ℕ)^s
  have pN : p<N := Nat.pow_lt_pow_right (by decide) lt
  have ap : 0<N-p := by omega
  have aN : N-p<N := by have := Nat.two_pow_pos s; omega
  have h : FirstHit N (N-p) (N-(N-p)) := (maximal_row_iff ap aN).mpr (by
    intro z az zn r hr
    obtain ⟨q,b,hq⟩ := exists_first_hit (ap.trans az) zn
    have eq := firstHit_unique hq hr
    obtain ⟨e,_,er⟩ := period_power (ap.trans az) zn.le hr
    have small : r<p := by omega
    have es : e<s := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (er ▸ small)
    have dv : r∣p := er.symm ▸ pow_dvd_pow 2 es.le
    exact Nat.dvd_sub (dv.trans (pow_dvd_pow 2 lt.le)) dv)
  simpa only [show N-(N-p)=p by omega] using h

theorem canonical_binary_depth_transport (H : Leveled) (t : LTerm)
    {s k : ℕ} (lt : s<k) :
    2^(action H t k)-observer H t k (2^k-2^s) = 2^(action H t s) := by
  let w := shiftWord (2^k-2^s-1)
  have sp : 2^s<2^k := Nat.pow_lt_pow_right (by decide) lt
  have eq : evalL k w=2^k-2^s := by
    unfold w
    rw [shiftWord_eval,show 2^k-2^s-1+1=2^k-2^s by omega]
    exact positiveResidue_identity (by omega) (Nat.sub_le ..)
  have sigw : sig H w=s := by
    have low : s≤sig H w := (sig_zero H w s).mp ((eval_dvd w lt.le).mp (by
      rw [eq]
      exact Nat.dvd_sub (pow_dvd_pow 2 lt.le) dvd_rfl))
    have no : ¬s+1≤sig H w := by
      intro large
      have d := (eval_dvd w (Nat.succ_le_of_lt lt)).mpr ((sig_zero H w (s+1)).mpr large)
      rw [eq] at d
      have forbid : 2^(s+1)∣2^s := by
        have dv := Nat.dvd_sub (pow_dvd_pow 2 (Nat.succ_le_of_lt lt)) d
        rwa [show 2^k-(2^k-2^s)=2^s by omega] at dv
      exact (not_lt_of_ge (Nat.le_of_dvd (Nat.two_pow_pos s) forbid))
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self s))
    omega
  have wper : FirstHit (2^k) (evalL k w) (2^s) := eq.symm ▸ dyadic_suffix lt
  have wbound : k≤action H w s :=
    (sig_zero H _ k).mp ((action_zero wper s).mpr dvd_rfl)
  let n := action H t k
  let h := action H t s
  let u := LTerm.dot t w
  have sign : sig H u=h := by
    change sig H (.dot t w)=action H t s
    rw [sig_app,sigw]
  have hn : h<n := action_mono H t lt
  have hup : n≤action H u h := by
    change action H t k≤action H (.dot t w) (action H t s)
    rw [action_app]
    exact (action_mono H t).monotone wbound
  have per : FirstHit (2^n) (evalL n u) (2^h) :=
    sign ▸ min_period_until_image H u (sign.symm ▸ hn.le) (sign.symm ▸ hup)
  have un : evalL n u<2^n :=
    lt_of_le_of_ne (evalL_range n u).2 (fun e =>
      hn.not_ge (sign ▸ (sig_zero H u n).mp e))
  have div : 2^h∣evalL n u :=
    (eval_dvd u hn.le).mpr ((sig_zero H u h).mpr sign.ge)
  have depth := terminal_observer_depth per (evalL_range n u).1 un.le le_rfl div
    (Nat.sub_lt (Nat.two_pow_pos h) Nat.one_pos)
  rw [show 2^h-(2^h-1)=1 by have := Nat.two_pow_pos h;omega,
    (value_source _).first (evalL_range n u).1 un] at depth
  have result : 2^n-evalL n u=2^h := by omega
  change 2^n-evalL n (.dot t w)=2^h at result
  rw [observe_app,eq] at result
  exact result

/-- Above a dyadic depth boundary D, the row at depth D+d has at
most 2d distinct possible values before its first top, uniformly in D.
Projection modulo D leaves the last d residues, with at most two
representatives in the actual upper D+d cells. -/
theorem small_period_after_boundary {k s d q : ℕ}
    (dk : 0<d) (ds : d<2^s) (width : 2^s+d<2^k) (sk : s≤k)
    (hit : FirstHit (2^k) (2^k-2^s-d) q) :
    q≤2*d := by
  let p := (2:ℕ)^s
  let N := (2:ℕ)^k
  let a := N-p-d
  have ap : 0<a := by dsimp [a,N,p];omega
  have aN : a<N := by dsimp [a,N,p];omega
  have dp : d<p := ds
  have aeq : a=(N-p)-(d : ℕ) := rfl
  have pDv : p∣N-p := Nat.dvd_sub (pow_dvd_pow 2 sk) dvd_rfl
  have resA : PositiveResidue p a=p-d := by
    have c : N-p≥p := by
      have gt : s<k := by
        by_contra! le
        have h := le_antisymm le sk
        subst k
        omega
      have dbl : 2^(s+1)≤2^k := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt gt)
      rw [pow_succ] at dbl
      dsimp [N,p]
      omega
    have repr : a=(N-p-p)+(p-d) := by omega
    have div : p∣N-p-p := Nat.dvd_sub pDv dvd_rfl
    rw [repr]
    have mod : (N-p-p+(p-d)-1)%p=p-d-1 := by
      rw [show N-p-p+(p-d)-1=(p-d-1)+(N-p-p) by omega,
        Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    simp [PositiveResidue,mod]
    omega
  by_cases short : q≤d
  · omega
  let j := d+1
  have jq : j≤q := by dsimp [j];omega
  have jN : j≤N := jq.trans hit.2.1
  let value_j := value N a j
  have above : N-p<value_j := by
    have lower := grows_before_hit ap aN (show 0<j by omega) jN
      (fun i ip il => hit.2.2.2 i ip (il.trans_le jq))
    dsimp [a,j,value_j] at *
    omega
  have res : p-d<PositiveResidue p value_j := by
    have e := dyadic_projection s (pow_dvd_pow 2 sk) a j ap aN.le (show 0<j by omega) jN
    change PositiveResidue p value_j =
      value p (PositiveResidue p a) (PositiveResidue p j) at e
    rw [e,resA]
    exact (value_range (show 0<p-d by omega) (Nat.sub_le ..)
      (positiveResidue_pos ..) (positiveResidue_le (Nat.two_pow_pos s) _)).2.2 (by omega)
  have high : N-d<value_j := by
    by_contra! low
    let r := value_j-(N-p)
    have rp : 0<r := by dsimp [r];omega
    have rb : r≤p-d := by dsimp [r];omega
    have eq : value_j=(N-p)+r := by dsimp [r];omega
    have mod : (N-p+r-1)%p=r-1 := by
      rw [show N-p+r-1=(r-1)+(N-p) by omega,
        Nat.add_mod, Nat.mod_eq_zero_of_dvd pDv, Nat.add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have rev : PositiveResidue p value_j=r := by
      rw [eq,PositiveResidue,mod]
      omega
    rw [rev] at res
    omega
  have diff := trace_growth ap aN hit (show 0<j by omega) jq le_rfl
  rw [hit.2.2.1] at diff
  change value_j+(q-j)≤N at diff
  dsimp [j] at *
  omega

/-- A translated row retains adjacency if the original row hits the
top at a power strictly smaller than the translator's fixed block. -/
theorem observer_adjacent_of_small_period (H : Leveled) (t : LTerm) {k x q : ℕ}
    (xp : 0<x) (xk : x<2^k) (qx : FirstHit (2^k) x q)
    (small : q<2^(sig H t)) (ck : sig H t≤k) :
    observer H t k (x+1)=observer H t k x+1 := by
  let n := action H t k
  let s := sig H t
  let a := evalL n t
  have kn : k≤n := AppSourceSupply.le_act (canonicalAlgebra H) (Quotient.mk termSetoid t) k
  have sn : s≤n := ck.trans kn
  have ap := (evalL_range n t).1
  have an := (evalL_range n t).2
  have dv : 2^s∣a := (eval_dvd t sn).mpr ((sig_zero H _ s).mpr le_rfl)
  have first := period_at_image H t k
  let F := observer H t k
  have pos : 0<F x := (value_range ap an xp (xk.le.trans first.2.1)).1
  have fN : F x<2^n := first.2.2.2 x xp xk
  obtain ⟨r,hr⟩ := firstHit_any_row pos fN.le
  have rdiv : r∣F q :=
    (hit_iff_dvd pos fN.le hr (value_range ap an qx.1 (qx.2.1.trans first.2.1)).1
      (value_range ap an qx.1 (qx.2.1.trans first.2.1)).2.1).mp (by
        change value (2^n) (value (2^n) a x) (value (2^n) a q)=2^n
        rw [←row_block_mul first ap an xp xk.le qx.1 qx.2.1,qx.2.2.1,first.2.2.1])
  obtain ⟨j,_,er⟩ := period_power pos fN.le hr
  obtain ⟨i,_,eq⟩ := period_power xp xk.le qx
  have is : i<s := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (eq ▸ small)
  have proj : PositiveResidue (2^s) (F q)=q := by
    change PositiveResidue (2^s) (value (2^n) a q)=_
    have pr := dyadic_projection s (pow_dvd_pow 2 sn) a q ap an qx.1 (qx.2.1.trans first.2.1)
    rw [(positiveResidue_top_iff (Nat.two_pow_pos s) ap).mpr dv,
      positiveResidue_identity qx.1 small.le,(value_source _).top qx.1 small.le] at pr
    exact pr
  have ji : j ≤ i := by
    by_contra! no
    have sub : 2^(i+1)∣F q := (pow_dvd_pow 2 no).trans (er ▸ rdiv)
    have dv' := (residue_dvd_iff (Nat.two_pow_pos s)
      (value_range ap an qx.1 (qx.2.1.trans first.2.1)).1 (pow_dvd_pow 2 is)).mpr sub
    have eq' := proj ▸ dv'
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd qx.1 eq')) (eq.symm ▸
      Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self i))
  by_cases top : a=2^n
  · change value (2^n) a (x+1)=value (2^n) a x+1
    rw [top,(value_source _).top (by omega) ((Nat.succ_le_of_lt xk).trans first.2.1),
      (value_source _).top xp (xk.le.trans first.2.1)]
  have rdv : r∣a := er.symm ▸ (pow_dvd_pow 2 (ji.trans is.le)).trans dv
  have next := (hits_first_iff_dvd pos fN hr (show 0<a+1 by omega)
    (show a+1≤2^n from Nat.succ_le_of_lt (lt_of_le_of_ne an top))).mpr (by simpa using rdv)
  exact ((value_source (2^n)).next ap (lt_of_le_of_ne an top) xp (xk.trans_le first.2.1)).trans next

/-- Finite shoulders immediately above a dyadic boundary transport
with their offsets unchanged once the critical point has enough
room. This is a real family of limit-order comparisons, not binary
substitution on the entire reverse-depth chain. -/
theorem observer_finite_shoulder (H : Leveled) (t : LTerm)
    {s k d : ℕ} (sk : s<k) (dsmall : d<2^s)
    (room : 2*d<2^(sig H t)) (ck : sig H t≤k) :
    2^(action H t k)-observer H t k (2^k-(2^s+d)) = 2^(action H t s)+d := by
  let p := (2:ℕ)^s
  let N := (2:ℕ)^k
  let M := (2:ℕ)^(action H t k)
  let b := (2:ℕ)^(action H t s)
  let F := observer H t k
  have pn : 2*p≤N := by
    have le : 2^(s+1)≤2^k := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt sk)
    rw [pow_succ,Nat.mul_comm] at le
    exact le
  change d<p at dsmall
  change M-F (N-(p+d))=b+d
  induction d with
  | zero => simpa only [Nat.add_zero] using canonical_binary_depth_transport H t sk
  | succ d ih =>
    have e := ih (by omega) (by omega)
    let x := N-(p+(d+1))
    have xp : 0<x := by dsimp [x];omega
    have xk : x<N := by dsimp [x];omega
    obtain ⟨q,hq⟩ := firstHit_any_row xp xk.le
    have fit : q<2^(sig H t) :=
      (small_period_after_boundary (show 0<d+1 by omega) dsmall (by omega) sk.le
        (show FirstHit N (N-p-(d+1)) q by simpa only [Nat.sub_sub] using hq)).trans_lt room
    have one := observer_adjacent_of_small_period H t xp xk hq fit ck
    have eq : x+1=N-(p+d) := by dsimp [x];omega
    change F (x+1)=F x+1 at one
    rw [eq] at one
    have xn : x≤M := xk.le.trans (period_at_image H t k).2.1
    have bnd := (value_range (evalL_range (action H t k) t).1
      (evalL_range (action H t k) t).2 xp xn).2.1
    change F x≤M at bnd
    change M-F x=b+(d+1)
    have bpos : 0<b := Nat.two_pow_pos _
    omega

#print axioms small_period_after_boundary
#print axioms observer_finite_shoulder
#print axioms dyadic_suffix
#print axioms canonical_binary_depth_transport
#print axioms terminal_observer_depth
#print axioms reverse_key_at_critical_transport
#print axioms period_at_image
#print axioms observe_app_lt_iff
#print axioms transported_comparison
end LogicUnity.CrossRepo.AppMovingObserver
