import LogicUnity.CrossRepo.DotWitnessForkRecordGeometry
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

set_option maxHeartbeats 700000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFirstCase GeminiWitnessForwardBand
open RealizeFiniteOrbits RealizeQiUniversality
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open RealizeAbstractTables AppFiniteSourceSupply

/-- At the equality endpoint P, any genuine crossing before the final
input forces the literal row to be strictly below the canonical
upper-fork row. We retain the actual crossing word and its numeral,
so the bound is on the whole row at P+1, not only a zero bit at R. -/
theorem crossing_literal_bound {p n : ℕ} {g:LTerm}
    (rB:Returns (2^(p+n)) (2^p))
    (rR:Returns (2^(p+n+n)) (2^p))
    (gs:sigN (2^(p+n+n+n+n)+1) g=2^p)
    (ga:actN (2^(p+n+n+n+n)+1) g (2^p)=2^(p+n))
    (gb:actN (2^(p+n+n+n+n)+1) g (2^(p+n))=2^(p+n+n+n+n))
    (cross:∃ b, b<2^(p+n) ∧ actN (2^(p+n+n+n+n)+1) g b=2^(p+n+n)):
    ∃ c, 2^(p+n)≤c ∧ c<2^(p+n+n) ∧
      Triple c (2^(p+n+n)) (2^(p+n+n+n+n)) ∧
      evalL (2^(p+n+n+n+n)+1) g<2^(2^(p+n+n))-2^c := by
  let A:=2^p
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let P:=2^(p+n+n+n+n)
  let N:=P+1
  have n0:0<n:=by have h:=exp_lt rB.lt;omega
  have AB:A<B:=pow_lt (by omega)
  have BR:B<R:=pow_lt (by omega)
  have RP:R<P:=pow_lt (by omega)
  have PN:P<N:=Nat.lt_succ_self _
  have BN:B<N:=BR.trans (RP.trans PN)
  obtain ⟨b,bb,bh⟩:=cross
  have bh':R≤actN N g (B-1):=
    (show actN N g b=R from bh).symm.trans_le (actN_mono N g (Nat.le_sub_one_of_lt bb))
  have aR:actN N g A<R:=ga.trans_lt BR
  obtain ⟨i,j,ai,ij,jb,lo,hi,t⟩:=rB.cross_at aR bh'
  obtain ⟨w,ws,wx,wb⟩:=(triple_iff (ij.trans (jb.trans BN)) (jb.trans BN) BN).mp t
  let c:=actN N g i
  have cb:B≤c:=ga.symm.trans_le (actN_mono N g ai)
  have cp:0<c:=(Nat.two_pow_pos _).trans_le cb
  have cs:sigN N (.dot g w)=c:=by rw [sigN_app,ws]
  have wJ:actN N (.dot g w) (actN N g j)=P:=by rw [actN_app,wb,gb]
  have upp:actN N (.dot g w) R≤P:=(actN_mono _ _ hi).trans_eq wJ
  have rEq:2^(p+(n+n))=R:=by dsimp [R];rw [Nat.add_assoc]
  have pEq:2^(p+(n+n)+(n+n))=P:=by dsimp [P];simp only [Nat.add_assoc]
  have rr:Returns (2^(p+(n+n))) (2^p):=by rw [rEq];exact rR
  have low: P≤actN N (.dot g w) R:=by
    have l:=rr.band (.dot g w) (actN_fix (cp.trans_eq cs.symm))
      (by rw [rEq];exact cs.trans_lt lo) (by rw [rEq];exact upp.trans_lt PN)
    rwa [pEq,rEq] at l
  have weq:actN N (.dot g w) R=P:=upp.antisymm low
  have jEq:actN N g j=R:=by
    rcases hi.eq_or_lt with e|e
    · exact e.symm
    have z:=actN_strict_active e (weq.trans_lt PN)
    rw [wJ,weq] at z
    exact False.elim ((Nat.lt_irrefl _) z)
  have first:actN N (.dot g w) c=R:=by
    change actN N (.dot g w) (actN N g i)=R
    rw [actN_app,wx,jEq]
  have trip:Triple c R P:=(triple_iff (lo.trans (RP.trans PN)) (RP.trans PN) PN).mpr ⟨_,cs,first,weq⟩
  have num:evalL N (.dot g w)=2^R-2^c:=by
    have l:=pinned (p:=p) (n:=n+n) rr (.dot g w) cp
      (by rw [rEq];exact lo)
      (by rw [pEq];exact cs)
      (by rw [pEq,rEq];exact first)
      (by rw [pEq,rEq];exact weq)
    rwa [pEq,rEq] at l
  have active:sigN N g<N:=gs.trans_lt (AB.trans BN)
  have hlt:evalL N g<evalL N (.dot g w):=active_lt w le_rfl active
  exact ⟨c,cb,lo,trip,hlt.trans_eq num⟩

/-- Every actual bad slice at the first raised dyadic endpoint is
below the full canonical upper-fork numeral. In particular no
additional high-block rows need be inspected to look for a bad
winner in this endpoint window. -/
theorem slice_bad_bound {q d i x:ℕ} (H:Leveled)
    (h:Range q d (4*d)) (hi:i<d)
    (s:Slice q d (2^(q+4*d)) x) (bad:¬Base q d i x):
    x<2^(2^(q+(d+d)))-2^(2^(q+d)) := by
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
  -- Base 1 fixes the critical residue, independently of the endpoint.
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
  have rB:=h.toFrame.source
  obtain ⟨k,hk⟩:=h.gap
  have dEq:2^(k+1)=d+d:=by rw [hk,pow_succ,Nat.mul_two]
  have dDiv:2^(k+1)∣q:=by rw [dEq];exact h.toFrame.aligned
  have rR:Returns R A:=by
    have r:Returns (2^(q+2^(k+1))) A:=(Scale.divides dDiv).returns
    rwa [dEq] at r
  have rR':Returns (2^(q+d+d)) A:=by simpa only [R,Nat.add_assoc] using rR
  have PEq:2^(q+d+d+d+d)=P:=by congr 1;omega
  obtain ⟨c,cb,cr,_,lt⟩:=crossing_literal_bound (p:=q) (n:=d) rB rR'
    (by rw [PEq];exact gs) (by rw [PEq];exact ga)
    (by rw [PEq];exact gb)
    ⟨b,bb,by rw [PEq,Nat.add_assoc q d d];exact hit⟩
  have cge:2^B≤2^c:=pow_le cb
  rw [PEq,Nat.add_assoc q d d] at lt
  have z:evalL N g<2^R-2^c:=lt
  exact num.symm.trans_lt (z.trans_le (Nat.sub_le_sub_left cge _))

#print axioms crossing_literal_bound
#print axioms slice_bad_bound
end LogicUnity.CrossRepo.DotWitnessForkRecord
