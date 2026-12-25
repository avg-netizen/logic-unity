import LogicUnity.CrossRepo.DotWitnessForkRecordResidual
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised

/-- A fork two scales earlier forces the exact canonical period
record at the present lower band. This is an all-scale statement,
not an assertion of the still-open upper fork. -/
theorem two_scales_record {q k : ℕ}
    (qp:∃ j : ℕ,q=2^j)
    (room:2^(k+4)≤q)
    (lo:Fork q (2^k) (4*2^k)) :
    ¬EarlierLive (2^(q+2^(k+2))) (2^(q+2^(k+2)+2^(k+2))) (2^q) := by
  let d:=2^k
  let n:=2^(k+2)
  let J:=2^(q+2^(k+1))
  let A:=2^q
  let B:=2^(q+n)
  let R:=2^(q+n+n)
  have d0:0<d:=Nat.two_pow_pos _
  have nEq:n=4*d:=by dsimp [n,d];rw [pow_succ,pow_succ];ring
  have JEq:2^(k+1)=2*d:=by dsimp [d];rw [pow_succ];ring
  have roomEq:2^(k+4)=4*n:=by dsimp [n];rw [show k+4=k+2+2 by omega,pow_succ,pow_succ];ring
  have p0:0<q:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) room
  have n2:2≤n:=by omega
  have room':2*n≤q:=by rw [roomEq] at room;omega
  have dvd4:2^(k+4)∣q:=by
    obtain ⟨j,rfl⟩:=qp
    exact pow_dvd_pow 2 (exp_le room)
  have dvd3:2^(k+3)∣q:=(pow_dvd_pow 2 (by omega)).trans dvd4
  have dvd2:2^(k+2)∣q:=(pow_dvd_pow 2 (by omega)).trans dvd4
  have dvd1:2^(k+1)∣q:=(pow_dvd_pow 2 (by omega)).trans dvd4
  have rA:Returns A 1:=by
    obtain ⟨j,rfl⟩:=qp
    exact returns_tower j
  have rA0:Returns A 0:=returns_pow _
  have rB:Returns B A:=(Scale.divides dvd2).returns
  have AJ:A<J:=pow_lt (by omega)
  have JB:J<B:=pow_lt (by rw [JEq,nEq];omega)
  have first:Triple A J B:=(Scale.divides dvd2).jump
  have tdiv:2^(k+1)∣q+2^(k+1):=dvd_add dvd1 (dvd_refl _)
  have tail:Returns B J:=by
    have t:Returns (2^(q+2^(k+1)+2^(k+1))) J:=(Scale.divides tdiv).returns
    rw [JEq,show q+2*d+2*d=q+n by rw [nEq];omega] at t
    exact t 
  have rlo:¬ Fork q (2*d) (8*d):=next_fork_false qp ⟨k,rfl⟩ (by rw [roomEq,nEq] at room;omega) lo
  have unique : ∀ c : ℕ, 0<c → c<B → Triple c B R → c=A := by
    intro c cp cb tr
    by_contra! ne
    have u:Triple (2^(q+2^(k+1))) (2^(q+2^(k+1+1))) (2^(q+2^(k+1+1)+2^(k+1+1))):=
      (second_source_iff (q:=q) (k:=k+1) (by simpa only [Nat.add_assoc] using dvd4)).mp
        ⟨c,cp,cb,ne,tr⟩
    apply rlo
    unfold Fork
    rw [JEq] at u
    change Triple (2^(q+2*d)) (2^(q+(2*d+2*d))) (2^(q+8*d))
    rw [show 2^(k+1+1)=4*d by exact nEq] at u
    simpa only [show q+4*d+4*d=q+8*d by omega, show 2*d+2*d=4*d by omega] using u
  have second:Triple (2^(q+d)) J B:=by
    unfold Fork at lo
    change Triple (2^(q+d)) (2^(q+2^(k+1))) (2^(q+n))
    rw [JEq,nEq,show 2*d=d+d by omega]
    exact lo
  intro early
  rcases (earlier_iff_alt_or_relative p0 n2 room' rA rA0 rB AJ JB first tail).mp early with alt|rel
  · obtain ⟨c,ac,cb,tr⟩:=alt
    exact ac.ne (unique _ ((Nat.two_pow_pos _).trans ac) cb tr).symm
  · exact no_relative_of_two_below AJ JB (Nat.two_pow_pos _) (pow_lt (by omega : q<q+d)).ne'
      (pow_lt (by rw [JEq];omega)) second unique rel

/-- At d=8 the entire aligned family has the canonical first
period record in the lower band. It does not by itself decide
Fork q 8 32 (or Every H q 8 32). -/
theorem eight_record {q : ℕ} (h:Range q 8 32) :
    ¬EarlierLive (2^(q+8)) (2^(q+16)) (2^q) := by
  have sc:Scale q q:=by obtain ⟨j,rfl⟩:=h.base; exact Scale.pow j
  have r:2^(1+4)≤q:=by have :=h.top;norm_num;omega
  have triple:Triple (2^2) (2^4) (2^8):=GeminiWitnessForwardFirstCase.triple_4_16_256
  have lo:Fork q 2 8:=sc.triple triple (by decide) (by decide) (by omega)
  have t:=two_scales_record (k:=1) h.base r lo
  simpa only [show 2^(1+2)=8 by decide,show q+8+8=q+16 by omega] using t

#print axioms two_scales_record
#print axioms eight_record
end LogicUnity.CrossRepo.DotWitnessForkRecord
