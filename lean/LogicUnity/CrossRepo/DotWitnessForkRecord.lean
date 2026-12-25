import LogicUnity.CrossRepo.DotWitnessRaisedBandFork
import LogicUnity.CrossRepo.RealizeTapePointwiseGeometric

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width
open DotWitnessRaisedBand
open RealizeLaverLimit (numeral_at)

variable {p n c : ℕ}

/-- An aligned fork and a single lower canonical jump force a whole
initial consecutive run in the upper row. Every earlier column has
no live image of the lower endpoint within the next band. Unlike the
two-source argument, the competing word need not realize a triple. -/
theorem live_record
    (rB : Returns (2^(p+n)) (2^p))
    (rR : Returns (2^(p+n+n)) (2^p))
    (cp : 0<c) (cb : c<2^(p+n))
    (lower : Triple c (2^(p+n)) (2^(p+n+n)))
    (upper : Triple (2^(p+n)) (2^(p+n+n)) (2^(p+n+n+n+n))) :
    ∀ g : LTerm, evalL (2^(p+n+n)+1) g < 2^(2^(p+n))-2^c →
      2^(p+n+n) < actN (2^(p+n+n)+1) g (2^(p+n)) := by
  let B := 2^(p+n)
  let R := 2^(p+n+n)
  let P := 2^(p+n+n+n+n)
  let N := P+1
  have n0:0<n:=by have h:=exp_lt rB.lt;omega
  have BR:B<R:=pow_lt (by omega)
  have RP:R<P:=pow_lt (by omega)
  have PN:P<N:=Nat.lt_succ_self _
  have B0:0<B:=Nat.two_pow_pos _
  obtain ⟨f,fsig,fB,fR⟩:=(triple_iff (N:=N) (BR.trans (RP.trans PN)) (RP.trans PN) PN).mp upper
  have rr:Returns (2^(p+(n+n))) (2^p):=by simpa only [Nat.add_assoc] using rR
  have pinUpper (w:LTerm) {a:ℕ} (a0:0<a) (ar:a<R)
      (sig:sigN N w=a) (fir:actN N w a=R) (sec:actN N w R=P):
      evalL N w=2^R-2^a:=by
    have code:=pinned (p:=p) (n:=n+n) rr w a0
      (by simpa only [R,N,P,Nat.add_assoc] using ar)
      (by simpa only [N,P,Nat.add_assoc] using sig)
      (by simpa only [N,P,R,Nat.add_assoc] using fir)
      (by simpa only [N,P,R,Nat.add_assoc] using sec)
    simpa only [N,P,R,Nat.add_assoc] using code
  let x:=2^R-2^B
  let v:=2^B-2^c
  let y:=2^R-2^c
  have fx:evalL N f=x:=pinUpper f B0 BR fsig fB fR
  let g₀:=shiftWord (v-1)
  obtain ⟨gs,ga,gb,gv⟩:=canonical_triple rB cp cb lower (N:=N) (by omega)
  have g₀sig:sigN N g₀=c:=gs
  have g₀a:actN N g₀ c=B:=ga
  have g₀b:actN N g₀ B=R:=gb
  have g₀v:evalL N g₀=v:=gv
  have fix:actN N f c=c:=actN_fix (fsig.symm ▸ cb)
  have hs:sigN N (.dot f g₀)=c:=by rw [sigN_app,g₀sig,fix]
  have ha:actN N (.dot f g₀) c=R:=by
    have z:=actN_app N f g₀ c
    rwa [fix,g₀a,fB] at z
  have hb:actN N (.dot f g₀) R=P:=by
    have z:=actN_app N f g₀ B
    rwa [fB,g₀b,fR] at z
  have num:evalL N (.dot f g₀)=y:=pinUpper _ cp (cb.trans BR) hs ha hb
  have vcell:Width.cell N x v=y:=by
    change value (2^N) (evalL N f) (evalL N g₀)=_ at num
    rwa [fx,g₀v] at num
  have cB:2^c<2^B:=pow_lt cb
  have bR:2^B<2^R:=pow_lt BR
  have RN:2^R<2^N:=pow_lt (RP.trans PN)
  have xp:0<x:=Nat.sub_pos_of_lt bR
  have xN:x<2^N:=lt_of_le_of_lt (Nat.sub_le _ _) RN
  have vp:1≤v:=Nat.sub_pos_of_lt cB
  have vB:v<2^B:=by dsimp [v];have :=Nat.two_pow_pos c;omega
  have vN:v≤2^N:=(vB.le.trans bR.le).trans RN.le
  have endEq:y=x+v:=by dsimp [x,v,y];omega
  have live:∀ j,1≤j→j<v→Width.cell N x j<2^N:=by
    intro j jp jt
    exact no_top_before fx ⟨xp,xN.le⟩ xN (BR.trans (RP.trans PN)).le
      (fB.trans_lt (RP.trans PN)) (by omega) (by omega)
  have run:=strict_run ⟨xp,xN.le⟩ vp vN live (vcell.trans endEq)
  intro g hg
  change evalL (R+1) g<v at hg
  change R<actN (R+1) g B
  by_contra! hact
  let j:=evalL (R+1) g
  let w:=shiftWord (j-1)
  have j0:0<j:=(evalL_range _ _).1
  have wL:evalL (R+1) w=j:=RealizeTapePointwise.numeral_at j0 (hg.le.trans (vB.le.trans (pow_le (by omega))))
  have same:=RoadWitnessRigid.same_residue (wL.trans (rfl : j=evalL (R+1) g))
  have wact:actN (R+1) w B≤R:=(same.2 B).trans_le hact
  have wr:actN N w B≤R:=by
    rw [actN_project (show R+1≤N by omega)] at wact
    omega
  have wN:evalL N w=j:=RealizeTapePointwise.numeral_at j0 (hg.le.trans vN)
  let Y:=x+j
  have wy:evalL N (.dot f w)=Y:=by
    change value (2^N) (evalL N f) (evalL N w)=_
    rw [fx,wN]
    exact run j j0 hg.le
  have Yact:actN N (.dot f w) R≤P:=by
    have z:=actN_app N f w B
    rw [fB] at z
    rw [z]
    exact (actN_mono N f wr).trans_eq fR
  have next:Width.cell N x (j+1)=Y+1:=by rw [run _ (by omega) (by omega)];unfold Y;omega
  have recu:=(value_source (2^N)).next xp xN (show 0<j from j0) (show j<2^N from hg.trans_le vN)
  change Width.cell N x (j+1)=Width.cell N (Width.cell N x j) (x+1) at recu
  rw [next,run j j0 hg.le] at recu
  change Y+1=Width.cell N Y (x+1) at recu
  have Yp:0<Y:=by unfold Y;omega
  have YN:Y<2^N:=by
    have : x+j<x+v:=Nat.add_lt_add_left hg _
    rw [←endEq] at this
    exact this.trans (lt_of_le_of_lt (Nat.sub_le _ _) RN)
  have xR:x+1≤2^R:=by dsimp [x];have :=Nat.two_pow_pos B;omega
  have xl:x+1≤2^N:=xR.trans RN.le
  have liveY:∀ j,1≤j→j<x+1→Width.cell N Y j<2^N:=by
    intro i ip it
    exact no_top_before wy ⟨Yp,YN.le⟩ YN (RP.trans PN).le
      (Yact.trans_lt PN) (by omega) (by omega)
  have strict:=strict_from_first ⟨Yp,YN.le⟩ YN xl liveY (by omega : 1<x+1)
  omega

#print axioms live_record
end LogicUnity.CrossRepo.DotWitnessForkRecord
