import LogicUnity.CrossRepo.DotWitnessForkRecordBadFork
import LogicUnity.CrossRepo.GeminiWitnessForwardFiveD

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFiveD

/-- For every aligned width divisible by four, a potential bad
split in the first dyadic endpoint reduces to one midpoint.
All sources in the first half are excluded by the two-scale
price, not examined one by one. -/
theorem midpoint_iff {q k:ℕ} (qd:2^(k+2)∣q) :
    (∃ i : ℕ, 2 ≤ i ∧ i < 2^(k+2) ∧
      Triple (2^(q+2^(k+2)+i)) (2^(q+2^(k+2)+2^(k+2)))
        (2^(q+4*2^(k+2)))) ↔
    Triple (2^(q+2^(k+2)+2^(k+1))) (2^(q+2^(k+2)+2^(k+2)))
      (2^(q+4*2^(k+2))) := by
  let m:=2^k
  let d:=2^(k+2)
  let p:=q+d
  have m0:0<m:=Nat.two_pow_pos _
  have dEq:d=4*m:=by dsimp [d,m];rw [pow_succ,pow_succ];ring
  have midEq:2^(k+1)=2*m:=by dsimp [m];rw [pow_succ];ring
  have pd:d∣p:=dvd_add qd (dvd_refl _)
  have p4:4*m∣p:=dEq ▸ pd
  have endEq:q+4*d=p+12*m:=by dsimp [p];omega
  let R:=2^(q+d+d)
  let Z:=2^(q+4*d)
  have RZ:R<Z:=pow_lt (by omega)
  have no_small : ∀ i : ℕ, 0 < i → i ≤ m → Triple (2^(p+i)) R Z → False := by
    intro i i0 im t
    have rEq:R=2^(p+4*m):=by dsimp [R,p];rw [dEq]
    have z:2^(p+4*m)<Z:=rEq.symm.trans_lt RZ
    have t' : Triple (2^(p+i)) (2^(p+4*m)) Z:=by rw [←rEq];exact t
    have h:2^(p+(20*m-4*i))≤Z:=two_step_scale_bound (q:=p) (k:=k)
      (c:=i) i0 im p4 z t'
    have l:=exp_le h
    change p+(20*m-4*i)≤q+4*d at l
    rw [endEq] at l
    omega
  constructor
  · rintro ⟨i,i0,id,t⟩
    change Triple (2^(p+i)) R Z at t
    change Triple (2^(p+2^(k+1))) R Z
    rcases le_or_gt i m with le|gt
    · exact False.elim (no_small i (by omega) le t)
    rcases lt_or_ge i (2*m) with low|high
    · have pm:2^k∣p+m:=dvd_add ((pow_dvd_pow 2 (by omega)).trans pd) (dvd_refl _)
      have tr:=t.back_exp (p:=p+m) pm (by omega) (by omega)
        (pow_le (by dsimp [R,p];omega)) RZ
      have e:Triple (2^(p+m)) R Z:=tr
      exact False.elim (no_small m m0 le_rfl e)
    · have pm:2^(k+1)∣p+2^(k+1):=dvd_add ((pow_dvd_pow 2 (by omega)).trans pd) (dvd_refl _)
      exact t.back_exp (p:=p+2^(k+1)) pm (by rw [midEq];omega)
        (by rw [midEq];omega) (pow_le (by dsimp [R,p];rw [midEq,dEq];omega)) RZ
  · intro t
    refine ⟨2^(k+1),?_ ,?_ ,t⟩
    · rw [midEq];omega
    · rw [midEq];change 2*m<d;rw [dEq];omega

/-- Existence of a non-tight candidate slice, distinct from the
question whether the original solver actually selects one. -/
def BadAtFour (q d:ℕ) : Prop :=
  ∃ i : ℕ, i<d ∧ ∃ x, Slice q d (2^(q+4*d)) x ∧ ¬Base q d i x

/-- In the two-source-lower setting, a bad slice exists exactly
when a genuine midpoint split exists. The reverse supplies an
actual nonminimal feasible lift rather than an isolated triple. -/
theorem bad_four_iff_midpoint {q k:ℕ} (h:Range q (2^(k+2)) (4*2^(k+2)))
    (H:Leveled) {J a:ℕ}
    (AJ:2^q<J) (JB:J<2^(q+2^(k+2)))
    (a4:4*2^q≤a) (aJ:a<J)
    (first:Triple (2^q) J (2^(q+2^(k+2))))
    (second:Triple a J (2^(q+2^(k+2))))
    (tail:Returns (2^(q+2^(k+2))) J) :
    BadAtFour q (2^(k+2)) ↔
      Triple (2^(q+2^(k+2)+2^(k+1))) (2^(q+2^(k+2)+2^(k+2)))
        (2^(q+4*2^(k+2))) := by
  let d:=2^(k+2)
  let P:=2^(q+4*d)
  let R:=2^(q+d+d)
  have d4:4≤d:=by change 2^2≤2^(k+2);exact pow_le (by omega)
  have qd:d∣q:=h.toFrame.divides
  have rR:Returns R (2^q):=by
    have div:2^(k+2+1)∣q:=by
      have eq:2^(k+2+1)=d+d:=by dsimp [d];rw [pow_succ,Nat.mul_two]
      rw [eq];exact h.toFrame.aligned
    have t:Returns (2^(q+2^(k+2+1))) (2^q):=(Scale.divides div).returns
    have e:2^(k+2+1)=d+d:=by dsimp [d];rw [pow_succ,Nat.mul_two]
    rw [e,←Nat.add_assoc] at t
    exact t
  have pe:2^(q+d+d+d+d)=P:=by congr 1;omega
  constructor
  · rintro ⟨i,hi,x,s,bad⟩
    obtain ⟨zero,ga,gb,b,bb,hit⟩:=finite_bad_data H h hi s bad
    let g:=shiftWord (x-1)
    apply (midpoint_iff (q:=q) (k:=k) qd).mp
    obtain ⟨j,j2,jd,tr⟩:=split_source_of_cross (p:=q) (n:=d) (g:=g)
      (by omega) rR AJ JB a4 aJ first second tail
      (by rw [pe];exact zero) (by rw [pe];exact ga) (by rw [pe];exact gb)
      ⟨b,bb,by rw [pe,Nat.add_assoc q d d];exact hit⟩
    rw [pe] at tr
    exact ⟨j,j2,jd,tr⟩
  · intro t
    have j2:2≤2^(k+1):=by change 2^1≤2^(k+1);exact pow_le (by omega)
    have jd:2^(k+1)<d:=pow_lt (by omega)
    have pR:2^(q+(d+d))<P:=pow_lt (by omega)
    obtain ⟨y,sy,_,br,_⟩:=h.split H (z:=2^(q+(d+d))) (p:=P) le_rfl pR j2 jd
      (by rw [←Nat.add_assoc];exact t)
    exact ⟨_,jd,y,sy,br.2⟩

/-- If the midpoint triple fails, every layout of the actual raised
family has a minimal forward image at the first endpoint. -/
theorem every_of_no_midpoint {q k:ℕ} (h:Range q (2^(k+2)) (4*2^(k+2)))
    (H:Leveled) {J a:ℕ}
    (AJ:2^q<J) (JB:J<2^(q+2^(k+2)))
    (a4:4*2^q≤a) (aJ:a<J)
    (first:Triple (2^q) J (2^(q+2^(k+2))))
    (second:Triple a J (2^(q+2^(k+2))))
    (tail:Returns (2^(q+2^(k+2))) J)
    (notMid:¬Triple (2^(q+2^(k+2)+2^(k+1))) (2^(q+2^(k+2)+2^(k+2)))
        (2^(q+4*2^(k+2)))) :
    Every H q (2^(k+2)) (4*2^(k+2)) := by
  have noBad:¬BadAtFour q (2^(k+2)):=fun b=>notMid ((bad_four_iff_midpoint h H AJ JB a4 aJ first second tail).mp b)
  have d4:4≤2^(k+2):=by change 2^2≤2^(k+2);exact pow_le (by omega)
  apply (h.arithmetic_all H (by omega)).mpr
  intro x f
  refine ⟨x,le_rfl,f,?_⟩
  by_contra! bad
  exact noBad ⟨_,by omega,x,f,bad⟩

#print axioms midpoint_iff
#print axioms bad_four_iff_midpoint
#print axioms every_of_no_midpoint
end LogicUnity.CrossRepo.DotWitnessForkRecord
