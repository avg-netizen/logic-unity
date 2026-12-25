import LogicUnity.CrossRepo.DotWitnessForkRecordBadBound

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFirstCase GeminiWitnessForwardBand
open RealizeFiniteOrbits RealizeQiUniversality AppSemanticCompletion RealizeQiSource
open RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open RealizeAbstractTables AppFiniteSourceSupply

/-- Equality crossing through a distinct source-return interval. -/
theorem upper_cross_exact {p n i j:ℕ} {g:LTerm}
    (rR:Returns (2^(p+n+n)) (2^p))
    (gb:actN (2^(p+n+n+n+n)+1) g (2^(p+n))=2^(p+n+n+n+n))
    (ij:i<j) (jb:j<2^(p+n))
    (ip:0<actN (2^(p+n+n+n+n)+1) g i)
    (lo:actN (2^(p+n+n+n+n)+1) g i<2^(p+n+n))
    (hi:2^(p+n+n)≤actN (2^(p+n+n+n+n)+1) g j)
    (t:Triple i j (2^(p+n))) :
    actN (2^(p+n+n+n+n)+1) g j=2^(p+n+n) ∧
      Triple (actN (2^(p+n+n+n+n)+1) g i) (2^(p+n+n)) (2^(p+n+n+n+n)) := by
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let P:=2^(p+n+n+n+n)
  let N:=P+1
  have bn:B<N:=(pow_le (by omega : p+n≤p+n+n+n+n)).trans_lt (Nat.lt_succ_self _)
  obtain ⟨w,ws,_,we⟩:=(triple_iff (ij.trans (jb.trans bn)) (jb.trans bn) bn).mp t
  have hs:sigN N (.dot g w)=actN N g i:=by rw [sigN_app,ws]
  have a:actN N (.dot g w) (actN N g j)=P:=by rw [actN_app,we,gb]
  have z:actN N (.dot g w) R≤P:=(actN_mono _ _ hi).trans_eq a
  have rEq:2^(p+(n+n))=R:=by dsimp [R];rw [Nat.add_assoc]
  have pEq:2^(p+(n+n)+(n+n))=P:=by dsimp [P];simp only [Nat.add_assoc]
  have rr:Returns (2^(p+(n+n))) (2^p):=by rw [rEq];exact rR
  have lower:P≤actN N (.dot g w) R:=by
    have l:=rr.band (.dot g w) (actN_fix (ip.trans_eq hs.symm))
      (by rw [rEq];exact hs.trans_lt lo)
      (by rw [rEq];exact z.trans_lt (Nat.lt_succ_self _))
    rwa [rEq,pEq] at l
  have eq:actN N g j=R:=by
    rcases hi.eq_or_lt with e|e
    · exact e.symm
    have k:=actN_strict_active e (z.trans_lt (Nat.lt_succ_self _))
    rw [a] at k
    exact False.elim (k.not_ge lower)
  refine ⟨eq,?_⟩
  have u:=t.transport ij jb bn (gb.trans_lt (Nat.lt_succ_self _))
  rwa [eq,gb] at u

/-- If the first source-return edge has two sources, one at least
four times its start, then an upper equality crossing necessarily
supplies a dyadic split source strictly after the second pin.
This excludes a spurious crossing at the first prescribed image. -/
theorem split_source_of_cross {p n J a : ℕ} {g:LTerm}
    (n2:2<n)
    (rR:Returns (2^(p+n+n)) (2^p))
    (AJ:2^p<J) (JB:J<2^(p+n))
    (a4:4*2^p≤a) (aJ:a<J)
    (first:Triple (2^p) J (2^(p+n))) (second:Triple a J (2^(p+n)))
    (tail:Returns (2^(p+n)) J)
    (zero:actN (2^(p+n+n+n+n)+1) g 0=0)
    (ga:actN (2^(p+n+n+n+n)+1) g (2^p)=2^(p+n))
    (gb:actN (2^(p+n+n+n+n)+1) g (2^(p+n))=2^(p+n+n+n+n))
    (cross:∃ b, b<2^(p+n) ∧ actN (2^(p+n+n+n+n)+1) g b=2^(p+n+n)):
    ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ Triple (2^(p+n+i)) (2^(p+n+n)) (2^(p+n+n+n+n)) := by
  let A:=2^p
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let P:=2^(p+n+n+n+n)
  let N:=P+1
  have AB:A<B:=AJ.trans JB
  have BR:B<R:=pow_lt (by omega)
  have RP:R<P:=pow_lt (by omega)
  have PN:P<N:=Nat.lt_succ_self _
  have BN:B<N:=BR.trans (RP.trans PN)
  have A0:0<A:=Nat.two_pow_pos _
  have a4B:4*A<B:=a4.trans_lt (aJ.trans JB)
  have p4:2^(p+2)=4*A:=by dsimp [A];rw [pow_add];norm_num <;> ring
  have e4:2^(p+n+2)=4*B:=by dsimp [B];rw [pow_add];norm_num <;> ring
  have g4:4*B≤actN N g (4*A):=by
    have v:actN N g (2^(p+2))<N:= (actN_mono _ _ (p4.trans_le a4B.le)).trans_lt (gb.trans_lt PN)
    have l:=growth_across zero (show p≤p+2 by omega) ga.ge v
    rw [show p+2-p=2 by omega,p4,e4] at l
    exact l
  have source:∃ c,4*B≤c ∧ c<R ∧ Triple c R P:=by
    obtain ⟨b,bb,bh⟩:=cross
    have last:R≤actN N g (B-1):=
      (show actN N g b=R from bh).symm.trans_le (actN_mono N g (Nat.le_sub_one_of_lt bb))
    rcases lt_or_ge (actN N g J) R with low|high
    · obtain ⟨i,j,ji,ij,jb,lo,hi,t⟩:=tail.cross_at low last
      have ge:4*B≤actN N g i:=g4.trans (actN_mono _ _ (a4.trans (aJ.le.trans ji)))
      obtain ⟨_,u⟩:=upper_cross_exact rR gb ij jb
        ((Nat.mul_pos (by decide) (Nat.two_pow_pos _)).trans_le ge) lo hi t
      exact ⟨_,ge,lo,u⟩
    · obtain ⟨eq,_⟩:=upper_cross_exact rR gb AJ JB
        ((Nat.two_pow_pos _).trans_eq ga.symm) (ga.trans_lt BR) high first
      have ge:4*B≤actN N g a:=g4.trans (actN_mono _ _ a4)
      have lo:actN N g a<R:=(actN_strict_active aJ
        ((actN_mono _ _ (aJ.le.trans JB.le)).trans_lt (gb.trans_lt PN))).trans_eq eq
      have t:=second.transport aJ JB BN (gb.trans_lt PN)
      rw [eq,gb] at t
      exact ⟨_,ge,lo,t⟩
  obtain ⟨c,cl,cu,t⟩:=source
  let b:=c.log2
  have c0:0<c:=(Nat.mul_pos (by decide) (Nat.two_pow_pos _)).trans_le cl
  have bl:2^b≤c:=Nat.log2_self_le c0.ne'
  have bu:c<2^(b+1):=Nat.lt_log2_self
  have elo:p+n+2≤b:=by
    have z:=exp_lt (e4.trans_le cl |>.trans_lt bu)
    omega
  have ehi:b<p+n+n:=exp_lt (bl.trans_lt cu)
  have dB:2^b+2^b≤R:=by rw [←Nat.mul_two,←pow_succ];exact pow_le (by omega)
  have btr:Triple (2^b) R P:=t.back_interval (dvd_refl _) bl
    (by rw [←Nat.mul_two,←pow_succ];exact bu) dB RP
  refine ⟨b-(p+n),by omega,by omega,?_⟩
  rw [show p+n+(b-(p+n))=b by omega]
  exact btr

/-- A bad slice at the first raised dyadic endpoint yields finite
critical-action data for the exact return crossing. -/
theorem finite_bad_data {q d i x:ℕ} (H:Leveled)
    (h:Range q d (4*d)) (hi:i<d)
    (s:Slice q d (2^(q+4*d)) x) (bad:¬Base q d i x):
    let g:=shiftWord (x-1)
    actN (2^(q+4*d)+1) g 0=0 ∧
    actN (2^(q+4*d)+1) g (2^q)=2^(q+d) ∧
    actN (2^(q+4*d)+1) g (2^(q+d))=2^(q+4*d) ∧
    ∃ b, b<2^(q+d) ∧ actN (2^(q+4*d)+1) g b=2^(q+(d+d)) := by
  let A:=2^q
  let B:=2^(q+d)
  let R:=2^(q+(d+d))
  let P:=2^(q+4*d)
  let N:=P+1
  let g:=shiftWord (x-1)
  have hroom:=h.room
  have d0:0<d:=by omega
  have AB:A<B:=pow_lt (by omega)
  have BR:B<R:=pow_lt (by omega)
  have RP:R<P:=pow_lt (by omega)
  have PN:P<N:=Nat.lt_succ_self _
  have BN:B<N:=BR.trans (RP.trans PN)
  have q4:4*d≤q:=by have :=h.top;omega
  obtain ⟨_,hf,_⟩:=bad_at_four_forces_firstFork h H q4 hi s bad
  have ph:2^(q+4*d)<2^(q+8*d):=pow_lt (by omega)
  obtain ⟨b,_,bb,hit⟩:=bad_at_firstFork_hits_cut h H q4 hf ph s hi bad
  have num:evalL N g=x:=RealizeTapePointwise.numeral_at s.1
    (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have baseLt:2^(q+d+1)<N:= (pow_lt (by omega)).trans (RP.trans PN)
  have a₁:AtBase g q d 1:=(base_at baseLt).mp (by rw [num];exact s.2.2.1)
  have gb:actN N g B=P:=(RealizeCompletion.Raised.cell (BR.le.trans RP.le)).mpr (by rw [num];exact s.2.2.2)
  have floor:=h.floor.winner_ok H
  have f1:=floor.residue h.toFrame (floor.twice h.toFrame (by omega) 1 h.room)
  have eq:=Nat.add_right_cancel (a₁.trans f1.symm)
  have aN:2^q<2^(q+d+1)+1:=(pow_lt (by omega)).trans (Nat.lt_succ_self _)
  have gsLow:sigN (2^(q+d+1)+1) g=A:=
    (RoadWitnessRigid.same_residue eq).1.trans ((finite_critical H aN
      (w:=selected q d (d+d))).mpr floor.1.choose_spec)
  have aLow:actN (2^(q+d+1)+1) g A=B:=
    ((RoadWitnessRigid.same_residue eq).2 A).trans ((finite_image H (w:=selected q d (d+d))
      aN.le (Nat.lt_succ_of_le (pow_le (by omega)))).mpr floor.first)
  have ga:actN N g A=B:=by
    rw [actN_project (show 2^(q+d+1)+1≤N from baseLt)] at aLow
    have : B<2^(q+d+1)+1:=Nat.lt_succ_of_le (pow_le (by omega))
    omega
  have gs:sigN N g=A:=by
    rw [sigN_project (show 2^(q+d+1)+1≤N from baseLt)] at gsLow
    have aLt:A<2^(q+d+1)+1:=aN
    omega
  exact ⟨actN_fix ((Nat.two_pow_pos _).trans_eq gs.symm),ga,gb,b,bb,hit⟩

#print axioms upper_cross_exact
#print axioms split_source_of_cross
#print axioms finite_bad_data
end LogicUnity.CrossRepo.DotWitnessForkRecord
