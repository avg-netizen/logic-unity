import LogicUnity.CrossRepo.DotWitnessForkRecordTransfer
import LogicUnity.CrossRepo.DotWitnessRaisedBandSourceClass

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised

variable {p n i j N : ℕ} {g : LTerm}

/-- An equality-height crossing of an aligned return is exact at its
middle point. Thus a crossing word is not free to overshoot and still
end at the square bound. -/
theorem exact_cross
    (rB : Returns (2^(p+n)) (2^p))
    (gb : actN N g (2^(p+n))=2^(p+n+n)) (rn : 2^(p+n+n)<N)
    (ij:i<j) (jb:j<2^(p+n)) (hi:0<actN N g i)
    (ai:actN N g i<2^(p+n)) (aj:2^(p+n)≤actN N g j)
    (t:Triple i j (2^(p+n))) :
    actN N g j=2^(p+n) ∧ Triple (actN N g i) (2^(p+n)) (2^(p+n+n)) := by
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  have bn:B<N:=(pow_le (by omega : p+n≤p+n+n)).trans_lt rn
  obtain ⟨w,ws,_,we⟩:=(triple_iff (ij.trans (jb.trans bn)) (jb.trans bn) bn).mp t
  have hs:sigN N (.dot g w)=actN N g i:=by rw [sigN_app,ws]
  have a:actN N (.dot g w) (actN N g j)=R:=by rw [actN_app,we,gb]
  have z:actN N (.dot g w) B≤R:=(actN_mono _ _ aj).trans_eq a
  have lo:=rB.band (.dot g w) (actN_fix (hi.trans_eq hs.symm)) (hs.trans_lt ai) (z.trans_lt rn)
  have eq:actN N g j=B:=by
    rcases aj.eq_or_lt with e|e
    · exact e.symm
    have k:=actN_strict_active e (z.trans_lt rn)
    rw [a] at k
    exact False.elim (k.not_ge lo)
  refine ⟨eq,?_⟩
  have u:=t.transport ij jb bn (gb.trans_lt rn)
  rwa [eq,gb] at u

/-- Every earlier row has small critical point and small first image
of zero, even if the row is not a positive-critical word. -/
theorem earlier_small {B R c : ℕ} {g:LTerm} (br:B≤R) (cp:0<c)
    (cb:c<B) (e:evalL (R+1) g<2^B-2^c):
    sigN (R+1) g<B ∧ actN (R+1) g 0<B := by
  let N:=R+1
  let x:=evalL N g
  change x<2^B-2^c at e
  have x0:0<x:=(evalL_range _ _).1
  have xb:x<2^B:=e.trans_le (Nat.sub_le _ _)
  have xN:x<2^N:=xb.trans_le (pow_le (by omega))
  have h1:sigN N g<B:=by
    by_contra! v
    exact (Nat.not_dvd_of_pos_of_lt x0 xb) ((sigN_at_table g (by omega)).mp v)
  have hx:x+1<2^B:=by
    have q:2≤2^c:=by change 2^1≤2^c;exact pow_le cp
    have :=pow_lt cb
    omega
  have val:evalL N (.dot g (dyadic 0))=x+1:=by
    change value (2^N) x (evalL N (dyadic 0))=_
    rw [dyadic_eval,pow_zero,positiveResidue_identity (by decide) (Nat.one_le_two_pow)]
    exact (value_source _).first x0 xN
  have h2:actN N g 0<B:=by
    by_contra! v
    have d:2^B∣evalL N (.dot g (dyadic 0)):=(sigN_at_table _ (by omega : B≤N)).mp v
    rw [val] at d
    exact Nat.not_dvd_of_pos_of_lt (by omega) hx d
  exact ⟨h1,h2⟩

/-- In the absence of any second positive source at the lower band,
an earlier live row must cross the middle of the first return edge.
It gives an actual relative word fixing the start and sending the
first intermediate anchor to B and B to R. -/
theorem relative_of_earlier_unique
    {J : ℕ} (_p0:0<p) (n2:2≤n) (np:n<p)
    (rA : Returns (2^p) 1) (rA0 : Returns (2^p) 0)
    (rB : Returns (2^(p+n)) (2^p))
    (AJ:2^p<J) (JB:J<2^(p+n))
    (first:Triple (2^p) J (2^(p+n)))
    (tail:Returns (2^(p+n)) J)
    (unique : ∀ c, 0<c → c<2^(p+n) →
      Triple c (2^(p+n)) (2^(p+n+n)) → c=2^p)
    (early : EarlierLive (2^(p+n)) (2^(p+n+n)) (2^p)) :
    ∃ g : LTerm, actN (2^(p+n+n)+1) g (2^p)=2^p ∧
      actN (2^(p+n+n)+1) g J=2^(p+n) ∧
      actN (2^(p+n+n)+1) g (2^(p+n))=2^(p+n+n) := by
  obtain ⟨g,eg,ag⟩:=early
  let A:=2^p
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let N:=R+1
  have A0:0<A:=Nat.two_pow_pos _
  have AB:A<B:=pow_lt (by omega)
  have BR:B<R:=pow_lt (by omega)
  have RN:R<N:=Nat.lt_succ_self _
  have BN:B<N:=BR.trans RN
  obtain ⟨gs,gz⟩:=earlier_small BR.le A0 AB eg
  have bg:actN N g B=R:=le_antisymm ag
    (small_band rB g gs gz (ag.trans_lt RN) ag).1
  have ge(i:ℕ)(inN:i≤N):i≤actN N g i:=RealizeFiniteObservers.ge g inN
  have pos : ∀ i : ℕ, 0 < i → i ≤ N → 0 < actN N g i := by
    intro i ip inN
    exact ip.trans_le (ge _ inN)
  have uq : ∀ c : ℕ, 0 < c → c < B → Triple c B R → c=A := unique
  have gApos:0<actN N g A:=pos _ A0 (AB.trans BN).le
  have twoAB:2*A<B:=by
    dsimp [A,B]
    rw [Nat.mul_comm 2 (2^p),←pow_succ]
    exact pow_lt (by omega)
  rcases lt_or_ge (actN N g A) B with ga|ga
  · rcases lt_or_ge (actN N g J) B with gj|gj
    · obtain ⟨i,j,ji,ij,jb,ai,aj,t⟩:=tail.cross BN gs gj
      obtain ⟨_,u⟩:=exact_cross rB bg RN ij jb (pos _ (A0.trans (AJ.trans_le ji)) (ij.le.trans (jb.le.trans BN.le))) ai aj t
      have v:=uq _ (pos _ (A0.trans (AJ.trans_le ji)) (ij.le.trans (jb.le.trans BN.le))) ai u
      exact False.elim ((AJ.trans_le (ji.trans (ge _ (ij.le.trans (jb.le.trans BN.le))))).ne v.symm)
    obtain ⟨jEq,u⟩:=exact_cross rB bg RN AJ JB gApos ga gj first
    have aEq:=uq _ gApos ga u
    exact ⟨g,aEq,jEq,bg⟩
  rcases Nat.eq_zero_or_pos (actN N g 0) with zero|positive
  · have gg:=growth_across zero (show p≤p+n by omega) ga (bg.trans_lt RN)
    have ga':actN N g A=B:=by
      rcases ga.eq_or_lt with e|e
      · exact e.symm
      have k:=Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos n)
      have l:=growth zero (p:=p) (n:=n) (bg.trans_lt RN)
      rw [bg] at l
      have mulEq:2^n * B=R:=by dsimp [B,R];rw [←pow_add];congr 1;omega
      exact False.elim ((k.trans_le l).ne mulEq)
    have gsa: A≤sigN N g:=by
      by_contra! sa
      have rA' : Returns (2^(0+p)) (2^0):=by simpa using rA
      have t:=rA'.band (p:=0) (n:=p) g zero (by simpa using sa) (by simpa using ga'.trans_lt BN)
      simp only [Nat.zero_add] at t
      change 2^(p+p)≤actN N g A at t
      rw [ga'] at t
      exact (pow_lt (show p+n<p+p by omega)).not_ge t
    have gsig:sigN N g=A:=by
      rcases gsa.eq_or_lt with e|e
      · exact e.symm
      exact False.elim (AB.ne ((actN_fix e).symm.trans ga'))
    have hit:=pinned rB g A0 AB gsig ga' bg
    exact False.elim (eg.ne hit)
  · have t:=rA0.triple.raise A0 (by omega) twoAB.le
    obtain ⟨gAeq,u⟩:=exact_cross rB bg RN A0 AB positive gz ga t
    have g0eq:=uq _ positive gz u
    have vv:=rA0.triple.transport A0 (by omega : A<2*A) (twoAB.trans BN)
      ((actN_mono _ _ twoAB.le).trans_lt (bg.trans_lt RN))
    rw [g0eq,gAeq] at vv
    have gt: B<actN N g (2*A):=
      (gAeq.symm.trans_lt (actN_strict_active (by omega : A<2*A)
        (gAeq.trans_lt BN)))
    have lt:actN N g (2*A)<R:=
      (actN_strict_active twoAB ((actN_mono _ _ twoAB.le).trans_lt (bg.trans_lt RN))).trans_eq bg
    obtain ⟨w,ws,_,wb⟩:=(triple_iff (N:=N) (AB.trans (gt.trans lt |>.trans RN))
      (gt.trans lt |>.trans RN) (lt.trans RN)).mp vv
    -- A positive source at B cannot have its next image below R.
    exact False.elim (lt.not_ge ((rB.band w (actN_fix (A0.trans_eq ws.symm))
      (ws.trans_lt AB) (wb.trans_lt (lt.trans RN))).trans_eq wb))

#print axioms exact_cross
#print axioms earlier_small
#print axioms relative_of_earlier_unique
end LogicUnity.CrossRepo.DotWitnessForkRecord
