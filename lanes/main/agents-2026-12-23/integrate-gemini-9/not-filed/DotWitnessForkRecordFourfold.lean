import LogicUnity.CrossRepo.DotWitnessForkRecordMidpoint

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFirstCase GeminiWitnessForwardFiveD

/-- An unscaled fork at d proves actual forward preservation at
the first dyadic endpoint of gap 4d, uniformly at every raised base.
The argument constructs two copies of the lower fork, at q and at
q+4d. The first makes every bad slice require a midpoint split;
the second excludes that split before the specified roof. -/
theorem every_fourfold_at_first_of_unscaled_fork {q k:ℕ}
    (k1:1≤k) (h:Range q (2^(k+2)) (4*2^(k+2)))
    (H:Leveled) (base:Fork 0 (2^k) (4*2^k)) :
    Every H q (2^(k+2)) (4*2^(k+2)) := by
  let m:=2^k
  let d:=2^(k+2)
  let p:=q+d
  let A:=2^q
  let J:=2^(q+2^(k+1))
  let B:=2^(q+d)
  let a:=2^(q+m)
  have m2:2≤m:=by change 2^1≤2^k;exact pow_le k1
  have dEq:d=4*m:=by dsimp [d,m];rw [pow_succ,pow_succ];ring
  have jEq:2^(k+1)=2*m:=by dsimp [m];rw [pow_succ,Nat.mul_comm]
  have qd:d∣q:=h.toFrame.divides
  have pd:d∣p:=dvd_add qd (dvd_refl _)
  have sc:Scale q d:=Scale.divides qd
  have scp:Scale p d:=Scale.divides pd
  have base':Triple (2^m) (2^(2*m)) (2^(4*m)):=by
    simpa only [Fork,Nat.zero_add,two_mul] using base
  have lower:Triple a J B:=by
    have t:=sc.triple base' (by omega) (by omega) (by rw [dEq])
    simpa only [a,J,B,jEq,dEq] using t
  have lowerShift:Fork p m (4*m):=by
    have t:=scp.triple base' (by omega) (by omega) (by rw [dEq])
    simpa only [Fork,two_mul] using t
  have dvd1:2^(k+1)∣q:=(pow_dvd_pow 2 (by omega)).trans qd
  have tdiv:2^(k+1)∣q+2^(k+1):=dvd_add dvd1 (dvd_refl _)
  have tail:Returns B J:=by
    have t:Returns (2^(q+2^(k+1)+2^(k+1))) J:=(Scale.divides tdiv).returns
    rw [jEq,show q+2*m+2*m=q+d by rw [dEq];omega] at t
    exact t
  have AJ:A<J:=pow_lt (by rw [jEq];omega)
  have JB:J<B:=pow_lt (by rw [jEq,dEq];omega)
  have aJ:a<J:=pow_lt (by rw [jEq];omega)
  have a4:4*A≤a:=by
    have l:2^(q+2)≤2^(q+m):=pow_le (by omega)
    rw [pow_add] at l
    change 2^q*4≤a at l
    rwa [Nat.mul_comm] at l
  have first:Triple A J B:=(Scale.divides qd).jump
  have no:¬Fork p (2*m) (3*d):=
    no_fork_below_eight_of_lower_fork (q:=p) (d:=m) (n:=3*d)
      ⟨k,rfl⟩ (dEq ▸ pd) lowerShift (by rw [dEq];omega)
  have notMid:¬Triple (2^(q+d+2^(k+1))) (2^(q+d+d)) (2^(q+4*d)):=by
    intro tr
    apply no
    unfold Fork
    change Triple (2^(p+2*m)) (2^(p+(2*m+2*m))) (2^(p+3*d))
    rw [show 2*m+2*m=d by rw [dEq];omega,show p+3*d=q+4*d by dsimp [p];omega]
    rwa [jEq] at tr
  exact every_of_no_midpoint h H AJ JB a4 aJ first lower tail notMid

/-- The previously open nonvacuous d=8 first-endpoint family is
settled, regardless of whether its bare fork exists. -/
theorem eight_every_at_thirtytwo {q:ℕ} (h:Range q 8 32) (H:Leveled) :
    Every H q 8 32 := by
  have base:Fork 0 (2^1) (4*2^1):=by
    simpa [Fork] using GeminiWitnessForwardFirstCase.triple_4_16_256
  exact every_fourfold_at_first_of_unscaled_fork (k:=1) le_rfl h H base

#print axioms every_fourfold_at_first_of_unscaled_fork
#print axioms eight_every_at_thirtytwo
end LogicUnity.CrossRepo.DotWitnessForkRecord
