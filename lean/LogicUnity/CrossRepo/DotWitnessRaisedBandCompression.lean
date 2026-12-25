import LogicUnity.CrossRepo.RealizeTapePointwiseBands
import LogicUnity.CrossRepo.RealizeTapePointwiseDescent

namespace LogicUnity.CrossRepo.DotWitnessRaisedBand
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise
open AppSingleLevelQiEvaluator (finite_gap)

variable {p q n N:ℕ} {f:LTerm}

/-- Equality-band numeral compression from an arbitrary dyadic input,
not just from 1. The endpoint bound itself enforces equality at each
intermediate doubling, and each such equality erases the new block. -/
theorem compressed_from (d:sigN N f<q) (a:actN N f 0=0)
    (l:q≤actN N f (2^p)) (v:actN N f (2^(p+n))<N)
    (u:actN N f (2^(p+n))≤2^n*q):
    evalL (2^n*q) f≤2^q:=by
  induction n with
  | zero => simpa using (evalL_range q f).2
  | succ n ih =>
    change actN N f (2^(p+n+1)) < N at v
    change actN N f (2^(p+n+1)) ≤ 2^(n+1)*q at u
    have b : 2^(p+n+1)<N := lt_of_not_ge fun e=>v.ne (actN_sat e _)
    have t:=pow_lt (show p+n<p+n+1 by omega)
    have r:actN N f (2^(p+n))<N:=(actN_mono N _ t.le).trans_lt v
    have s:2^n*q≤actN N f (2^(p+n)):=
      (Nat.mul_le_mul_left (2^n) l).trans (growth a r)
    have z:=stretch_step (n:=p+n) v
    have e:2^(n+1)*q=2*(2^n*q):=by rw [pow_succ];ring
    rw [e] at u ⊢
    have q0:q≤2^n*q:=Nat.le_mul_of_pos_left q (Nat.two_pow_pos _)
    have same:actN N f (2^(p+n))=2^n*q:=by omega
    have same':actN N f (2^(p+n+1))=2*(2^n*q):=by omega
    obtain ⟨g,_,gc,gy⟩:=(triple_iff (N:=N) (by omega : 0 < N) (t.trans b) b).mp (jump_pow (p+n))
    have c':=actN_app N f g 0
    have h':=actN_app N f g (2^(p+n))
    rw [a,gc,same] at c'
    rw [same,gy,same'] at h'
    rw [first_block c' h' (same'.symm.trans_lt v) (d.trans_le q0)]
    exact ih r same.le

/-- Shifted small_lift. Both the critical index and the image of zero
may be anywhere below the translated band endpoint. At equality
the numeral has no high block above the band. No total-F assumption. -/
theorem small_band (ret:Returns (2^(p+n)) (2^p)) (f:LTerm)
    (u:sigN N f<2^(p+n)) (l:actN N f 0<2^(p+n))
    (v:actN N f (2^(p+n))<N)
    (e:actN N f (2^(p+n))≤2^(p+n+n)):
    2^(p+n+n)≤actN N f (2^(p+n)) ∧ evalL (2^(p+n+n)) f≤2^(2^(p+n)):=by
  have b:2^(p+n)<N:=lt_of_not_ge fun t=>v.ne (actN_sat t _)
  by_cases a:actN N f 0=0 ∧ 2^(p+n)≤actN N f (2^p)
  · have g:=growth_pow a.1 a.2 v
    have g':2^n*2^(p+n)=2^(p+n+n):=by rw [Nat.mul_comm,←pow_add]
    have c:=compressed_from u a.1 a.2 v (by rwa [g'])
    rw [g'] at c
    exact ⟨g,c⟩
  have step:∃ g,sigN N (.dot f g)<2^(p+n) ∧ 0<sigN N (.dot f g) ∧
      actN N (.dot f g) (2^(p+n))≤actN N f (2^(p+n)):=by
    rcases lt_or_ge (actN N f (2^p)) (2^(p+n)) with w|w
    · obtain ⟨i,j,hi,ij,jb,fi,fj,t⟩:=ret.cross b u w
      obtain ⟨g,gc,_,gy⟩:=(triple_iff (ij.trans (jb.trans b)) (jb.trans b) b).mp t
      have m:sigN N (.dot f g)=actN N f i:=by rw [sigN_app,gc]
      have ipos : 0 < i := (Nat.two_pow_pos p).trans_le hi
      have k:=actN_strict_active ipos (l.trans b)
      refine ⟨g,m.trans_lt fi,by omega,?_⟩
      exact (actN_mono N (.dot f g) fj).trans_eq (by rw [actN_app,gy])
    have up:0<n:=by have r:=exp_lt ret.lt;omega
    have t:Triple 0 (2^p) (2^(p+n)):=
      (jump_pow p).raise (Nat.two_pow_pos _) (pow_lt (Nat.lt_succ_self _)) (pow_le (by omega))
    obtain ⟨g,gc,_,gy⟩:=(triple_iff (by omega : 0 < N) (ret.lt.trans b) b).mp t
    have m:sigN N (.dot f g)=actN N f 0:=by rw [sigN_app,gc]
    refine ⟨g,m.trans_lt l,by omega,?_⟩
    exact (actN_mono N (.dot f g) w).trans_eq (by rw [actN_app,gy])
  obtain ⟨g,d,t,z⟩:=step
  have r:=small_band ret (.dot f g) d ((actN_fix t).trans_lt (Nat.two_pow_pos _))
    (z.trans_lt v) (z.trans e)
  have Ntop:2^(p+n+n)≤N:=(r.1.trans z).trans v.le
  have bt:2^(p+n)≤2^(p+n+n):=pow_le (by omega)
  exact ⟨r.1.trans z,(active_lt g Ntop (u.trans_le bt)).le.trans r.2⟩
termination_by 2^(2^(p+n))-evalL (2^(p+n)) f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f b.le).mp u.not_ge

#print axioms compressed_from
#print axioms small_band
end LogicUnity.CrossRepo.DotWitnessRaisedBand
