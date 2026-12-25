import LogicUnity.CrossRepo.DotWitnessForkRecordThreeScale

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFiveD

/-- Complete large-source exclusion in the <8d band, using the
third misaligned scale at the original base. The second half is
rounded to the midpoint and transported through the shifted lower
fork, returning to the same first-quarter estimate. -/
theorem no_large_source_below_eight {q k c z:ℕ}
    (qd4:2^(k+4)∣q)
    (lower:Fork (q+2^(k+2)) (2^k) (4*2^k))
    (cb:4*2^(q+2^(k+2))≤c)
    (cr:c<2^(q+2^(k+2)+2^(k+2)))
    (rz:2^(q+2^(k+2)+2^(k+2))<z)
    (zz:z<2^(q+8*2^(k+2)))
    (t:Triple c (2^(q+2^(k+2)+2^(k+2))) z) : False := by
  let m:=2^k
  let d:=2^(k+2)
  let p:=q+d
  let B:=2^p
  let R:=2^(p+d)
  have m0:0<m:=Nat.two_pow_pos _
  have dEq:d=4*m:=by dsimp [d,m];rw [pow_succ,pow_succ];ring
  have midEq:2^(k+1)=2*m:=by dsimp [m];rw [pow_succ,Nat.mul_comm]
  have cut:2^(q+8*d)=2^(q+32*m):=by congr 1;omega
  have qd:d∣q:=(pow_dvd_pow 2 (by omega)).trans qd4
  have pd:d∣p:=dvd_add qd (dvd_refl _)
  have e4:2^(p+2)=4*B:=by dsimp [B];rw [pow_add];norm_num <;> ring
  have no_small : ∀ i : ℕ, 0 < i → i ≤ m → Triple (2^(p+i)) R z → False := by
    intro i i0 im t
    have pEq:p=q+4*m:=by dsimp [p];rw [dEq]
    have rEq:R=2^(q+4*m+4*m):=by dsimp [R];rw [pEq,dEq]
    have hz:2^(q+4*m+4*m)<z:=by rw [←rEq];exact rz
    have ht:Triple (2^(q+4*m+i)) (2^(q+4*m+4*m)) z:=by
      have u:Triple (2^(p+i)) (2^(p+d)) z:=t
      rw [pEq,dEq] at u
      exact u
    have l:=shifted_small_price (q:=q) (k:=k) (i:=i) qd4 i0 im hz ht
    exact zz.not_ge (cut.trans_le l.le)
  let b:=c.log2
  have c0:0<c:=(Nat.mul_pos (by decide) (Nat.two_pow_pos _)).trans_le cb
  have bl:2^b≤c:=Nat.log2_self_le c0.ne'
  have bu:c<2^(b+1):=Nat.lt_log2_self
  have blo:p+2≤b:=by have u:=exp_lt ((e4.trans_le cb).trans_lt bu);omega
  have bhi:b<p+d:=exp_lt (bl.trans_lt cr)
  have bb:2^b+2^b≤R:=by rw [←Nat.mul_two,←pow_succ];exact pow_le (by omega)
  have bt:=t.back_interval (dvd_refl _) bl
    (by rw [←Nat.mul_two,←pow_succ];exact bu) bb rz
  let i:=b-p
  have i2 : 2 ≤ i := by omega
  have id : i < d := by omega
  have eq:p+i=b:=by omega
  have tr:Triple (2^(p+i)) R z:=by rw [eq];exact bt
  rcases le_or_gt i m with le|gt
  · exact no_small i (by omega) le tr
  rcases lt_or_ge i (2*m) with low|high
  · have pm:2^k∣p+m:=dvd_add ((pow_dvd_pow 2 (by omega)).trans pd) (dvd_refl _)
    have tt:=tr.back_exp (p:=p+m) pm (by omega) (by omega) (pow_le (by omega)) rz
    exact no_small m m0 le_rfl tt
  have pm:2^(k+1)∣p+2^(k+1):=dvd_add ((pow_dvd_pow 2 (by omega)).trans pd) (dvd_refl _)
  have tt:=tr.back_exp (p:=p+2^(k+1)) pm (by rw [midEq];omega)
    (by rw [midEq];omega)
    (pow_le (by rw [midEq];change p+2*m+2*m≤q+d+d;dsimp [p];omega)) rz
  have tt':Triple (2^(p+2*m)) R z:=by rw [←midEq];exact tt
  have lo:Triple (2^(p+m)) (2^(p+2*m)) R:=by
    unfold Fork at lower
    change Triple (2^(p+m)) (2^(p+(m+m))) (2^(p+4*m)) at lower
    change Triple (2^(p+m)) (2^(p+2*m)) (2^(p+d))
    rw [dEq]
    simpa only [two_mul] using lower
  let N:=z+1
  have RN:R<N:=rz.trans (Nat.lt_succ_self _)
  have l:2^(p+m)<2^(p+2*m):=pow_lt (by omega)
  have r:2^(p+2*m)<R:=pow_lt (by omega)
  obtain ⟨w,ws,wa,wb⟩:=(triple_iff (N:=N) (r.trans RN) RN (Nat.lt_succ_self _)).mp tt'
  have fix:actN N w (2^(p+m))=2^(p+m):=actN_fix (l.trans_eq ws.symm)
  have trUpper:=lo.transport l r RN (wb.trans_lt (Nat.lt_succ_self _))
  rw [fix,wa,wb] at trUpper
  exact no_small m m0 le_rfl trUpper

/-- All crossings in the large-source region are impossible below
8d, not merely below 5d. -/
theorem no_big_cross_below_eight {q k z:ℕ}
    (h:Frame q (2^(k+2))) (q4:4*2^(k+2)≤q)
    (lower:Fork (q+2^(k+2)) (2^k) (4*2^k))
    (zz:z<2^(q+8*2^(k+2))) :
    ¬Cross (4*2^(q+2^(k+2))) (2^(q+2^(k+2)+2^(k+2))) z := by
  rintro ⟨c,cb,cr,y,ry,yz,t⟩
  let d:=2^(k+2)
  have b0:2^(q+d)≤c:=(Nat.le_mul_of_pos_left _ (by decide)).trans cb
  have qd4:2^(k+4)∣q:=by
    have d16:2^(k+4)=4*d:=by dsimp [d];rw [show k+4=k+2+2 by omega,pow_succ,pow_succ];ring
    obtain ⟨a,ha⟩:=h.base
    have u:2^(k+4)≤2^a:=by rw [d16,←ha];exact q4
    rw [ha]
    exact pow_dvd_pow 2 (exp_le u)
  have eq:=cut_exact_below_eight h q4 b0 (by simpa only [Nat.add_assoc] using cr)
    (by simpa only [Nat.add_assoc] using ry) yz zz t
  have eq':y=2^(q+d+d):=by simpa only [Nat.add_assoc] using eq
  rw [eq'] at t yz
  exact no_large_source_below_eight qd4 lower cb cr yz zz t

#print axioms no_large_source_below_eight
#print axioms no_big_cross_below_eight
end LogicUnity.CrossRepo.DotWitnessForkRecord
