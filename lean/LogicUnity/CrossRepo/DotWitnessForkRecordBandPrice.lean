import LogicUnity.CrossRepo.DotWitnessForkRecordMidpoint

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFiveD

/-- A transported crossing at the cut 2^(q+2d) in the entire
<8d band cannot overshoot the cut. The original source is
retained, not replaced by a rounded existential source. -/
theorem cut_exact_below_eight {q d c y z:ℕ} (r:Frame q d) (q4:4*d≤q)
    (cb:2^(q+d)≤c) (cr:c<2^(q+(d+d)))
    (ry:2^(q+(d+d))≤y) (yz:y<z) (z8:z<2^(q+8*d))
    (t:Triple c y z) : y=2^(q+(d+d)) := by
  rcases ry.eq_or_lt with eq|gt
  · exact eq.symm
  let b:=c.log2
  have c0:0<c:=(Nat.two_pow_pos _).trans_le cb
  have bl:2^b≤c:=Nat.log2_self_le c0.ne'
  have bu:c<2^(b+1):=Nat.lt_log2_self
  have qbl:q+d≤b:=by have w:=exp_lt (cb.trans_lt bu);omega
  have bup:b<q+(d+d):=exp_lt (bl.trans_lt cr)
  have bp:2^b+2^b≤2^(q+(d+d)):=by rw [←Nat.mul_two,←pow_succ];exact pow_le (by omega)
  have yb:2^b+2^b≤y:=bp.trans ry
  have h:=t.back_interval (dvd_refl _) bl
    (by rw [←Nat.mul_two,←pow_succ];exact bu) yb yz
  obtain ⟨k,hk⟩:=r.gap
  have de:2^(k+1)=d+d:=by rw [hk,pow_succ,Nat.mul_two]
  have div2:2^(k+1)∣q:=by rw [de];exact r.aligned
  have eq4:2^(k+2)=4*d:=by rw [pow_succ,de];omega
  have div4:2^(k+2)∣q:=by
    obtain ⟨a,ha⟩:=r.base
    have u:2^(k+2)≤2^a:=by rw [eq4,←ha];exact q4
    rw [ha]
    exact pow_dvd_pow 2 (exp_le u)
  have back:=h.back_exp div2 (show q≤b by omega) (by rw [de];exact bup)
    (by rw [de];exact ry) yz
  have price:2^(q+2^(k+1+2))≤z:=(back.sharp_price yz div4
    (Nat.zero_lt_succ k) (by rw [de];exact gt)).1
  have eq8:2^(k+1+2)=8*d:=by rw [pow_succ,pow_succ,de];omega
  rw [eq8] at price
  exact False.elim (z8.not_ge price)

/-- The shifted lower fork excludes *all* split sources at least
four times B, including nonpowers of two and nonpower roof values,
strictly below the 5d endpoint. -/
theorem no_large_source_below_five {q k c z:ℕ}
    (qd:2^(k+2)∣q)
    (lower:Fork (q+2^(k+2)) (2^k) (4*2^k))
    (cb:4*2^(q+2^(k+2))≤c)
    (cr:c<2^(q+2^(k+2)+2^(k+2)))
    (rz:2^(q+2^(k+2)+2^(k+2))<z)
    (zz:z<2^(q+5*2^(k+2)))
    (t:Triple c (2^(q+2^(k+2)+2^(k+2))) z) : False := by
  let m:=2^k
  let d:=2^(k+2)
  let p:=q+d
  let B:=2^p
  let R:=2^(p+d)
  have m0:0<m:=Nat.two_pow_pos _
  have dEq:d=4*m:=by dsimp [d,m];rw [pow_succ,pow_succ];ring
  have midEq:2^(k+1)=2*m:=by dsimp [m];rw [pow_succ,Nat.mul_comm]
  have cut:2^(q+5*d)=2^(p+16*m):=by congr 1;dsimp [p];omega
  have pd:d∣p:=dvd_add qd (dvd_refl _)
  have p4:4*m∣p:=dEq ▸ pd
  have e4:2^(p+2)=4*B:=by dsimp [B];rw [pow_add];norm_num <;> ring
  have no_small : ∀ i : ℕ, 0 < i → i ≤ m → Triple (2^(p+i)) R z → False := by
    intro i i0 im t
    have rEq:R=2^(p+4*m):=by dsimp [R];rw [dEq]
    have zlt:2^(p+4*m)<z:=rEq.symm.trans_lt rz
    have t' : Triple (2^(p+i)) (2^(p+4*m)) z:=by rw [←rEq];exact t
    have h:2^(p+(20*m-4*i))≤z:=two_step_scale_bound (q:=p) (k:=k)
      (c:=i) i0 im p4 zlt t'
    have lo:= (pow_le (show p+16*m≤p+(20*m-4*i) by omega)).trans h
    exact zz.not_ge (cut.trans_le lo)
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
    have tt:=tr.back_exp (p:=p+m) pm (by omega) (by omega)
      (pow_le (by omega)) rz
    exact no_small m m0 le_rfl tt
  have pm:2^(k+1)∣p+2^(k+1):=dvd_add ((pow_dvd_pow 2 (by omega)).trans pd) (dvd_refl _)
  have tt:=tr.back_exp (p:=p+2^(k+1)) pm (by rw [midEq];omega)
    (by rw [midEq];omega) (pow_le (by rw [midEq];change p+2*m+2*m≤q+d+d;dsimp [p];omega)) rz
  have l:2^(p+8*(2*m))≤z:=adjacent_fork_triple_bound
    (q:=p) (d:=m) ⟨k,rfl⟩ p4 lower
    (by rw [show p+4*m=p+d by rw[dEq]];exact rz)
    (by simpa only [midEq,show p+4*m=p+d by rw[dEq]] using tt)
  have e:2^(p+8*(2*m))=2^(p+16*m):=by congr 1;omega
  exact zz.not_ge (cut.trans_le (e.symm.trans_le l))

/-- No crossing with source in the large-image portion of the
return can occur anywhere in the <5d band. -/
theorem no_big_cross_below_five {q k z:ℕ}
    (h:Frame q (2^(k+2))) (q4:4*2^(k+2)≤q)
    (lower:Fork (q+2^(k+2)) (2^k) (4*2^k))
    (zz:z<2^(q+5*2^(k+2))) :
    ¬Cross (4*2^(q+2^(k+2))) (2^(q+2^(k+2)+2^(k+2))) z := by
  rintro ⟨c,cb,cr,y,ry,yz,t⟩
  let d:=2^(k+2)
  have b0:2^(q+d)≤c:= (Nat.le_mul_of_pos_left _ (by decide)).trans cb
  have z8:z<2^(q+8*d):=zz.trans (pow_lt (by have :=h.room;omega))
  have eq:=cut_exact_below_eight h q4 b0 (by simpa only [Nat.add_assoc] using cr)
    (by simpa only [Nat.add_assoc] using ry) yz z8 t
  have eq':y=2^(q+d+d):=by simpa only [Nat.add_assoc] using eq
  rw [eq'] at t yz
  exact no_large_source_below_five h.divides lower cb cr yz zz t

#print axioms cut_exact_below_eight
#print axioms no_large_source_below_five
#print axioms no_big_cross_below_five
end LogicUnity.CrossRepo.DotWitnessForkRecord
