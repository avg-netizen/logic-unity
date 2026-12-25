import LogicUnity.CrossRepo.DotWitnessForkRecordBoundary
import LogicUnity.CrossRepo.DotWitnessForkRecordBandEvery
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFirstCase GeminiWitnessForwardBand GeminiWitnessForwardFiveD
open AppRibbonCopy RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RealizeFiniteOrbits AppFiniteSourceSupply

/-- All actual holds are tight below 8d, if there is a two-source
first return edge and the shifted lower fork. This argument works
for the no-hit over-half case as well as a literal cut crossing. -/
theorem tight_at_or_below_eight {q k n:ℕ} {H:Leveled} {f:(initial H).A}
    (h:Range q (2^(k+2)) n) (w:Holds H q (2^(k+2)) n f)
    (n8:n≤8*2^(k+2)) {J a:ℕ}
    (AJ:2^q<J) (JB:J<2^(q+2^(k+2)))
    (a4:4*2^q≤a) (aJ:a<J)
    (first:Triple (2^q) J (2^(q+2^(k+2))))
    (second:Triple a J (2^(q+2^(k+2))))
    (tail:Returns (2^(q+2^(k+2))) J)
    (lower:Fork (q+2^(k+2)) (2^k) (4*2^k)) :
    Tight H q (2^(k+2)) f := by
  let d:=2^(k+2)
  let A:=2^q
  let B:=2^(q+d)
  let R:=2^(q+d+d)
  let Z:=2^(q+n)
  have d4:4≤d:=by change 2^2≤2^(k+2);exact pow_le (by omega)
  rcases lt_or_ge n (4*d) with n4|n4
  · exact w.four h.toFrame (by omega)
  have q4:4*d≤q:=by have :=h.top;omega
  have roof8:Z≤2^(q+8*d):=pow_le (by omega)
  have BR:B<R:=pow_lt (by omega)
  have RZ:R<Z:=pow_lt (by omega)
  have hB:(initial H).act f A=B:=w.first
  have hZ:(initial H).act f B=Z:=w.endpt
  have aGrow:4*B≤(initial H).act f a:=by
    have p4:2^(q+2)=4*A:=by dsimp [A];rw [pow_add];norm_num <;> ring
    have e4:2^(q+d+2)=4*B:=by dsimp [B];rw [pow_add];norm_num <;> ring
    have t:=growth w.zero w.first 2
    rw [p4,e4] at t
    exact t.trans (((initial H).act_strictMono f).monotone a4)
  by_contra! bad
  rcases lt_or_ge ((initial H).act f (B-1)) R with small|large
  · have small':(initial H).act f (2^(q+d)-1)<2^(q+(d+d)):=by simpa only [R,Nat.add_assoc] using small
    obtain ⟨z,u,cross⟩:=no_hit_bad_large w (by omega) small' bad
    have zz:z≤2^(q+8*d):=(u.trans_eq hZ).le.trans roof8
    have cr:Cross (4*B) R z:=by simpa only [R,Nat.add_assoc] using cross
    exact no_big_cross_at_or_below_eight h.toFrame q4 lower zz cr
  rcases lt_or_ge ((initial H).act f J) R with low|high
  · have cr:=cross_from tail low large
    have ge:4*B≤(initial H).act f J:=aGrow.trans (((initial H).act_strictMono f).monotone aJ.le)
    have c:Cross (4*B) R Z:=by have t:=cr.lower ge; rwa [hZ] at t
    exact no_big_cross_at_or_below_eight h.toFrame q4 lower roof8 c
  · have tr:=carry_triple first f
    rw [hB,hZ] at tr
    have yZ:(initial H).act f J<Z:=((initial H).act_strictMono f JB).trans_eq hZ
    have eq: (initial H).act f J=R:=by
      have t:=cut_exact_at_or_below_eight h.toFrame q4 le_rfl
        (by simpa only [R,Nat.add_assoc] using BR)
        (by simpa only [R,Nat.add_assoc] using high) yZ roof8 tr
      simpa only [R,Nat.add_assoc] using t
    have sec:=carry_triple second f
    rw [eq,hZ] at sec
    have cR:(initial H).act f a<R:=((initial H).act_strictMono f aJ).trans_eq eq
    have c:Cross (4*B) R Z:=⟨_,aGrow,cR,R,le_rfl,RZ,sec⟩
    exact no_big_cross_at_or_below_eight h.toFrame q4 lower roof8 c

/-- Uniform extension of the actual forward-preservation theorem
over the whole band n ≤ 8d for every fourfold gap d built from
an unscaled fork. It is strictly stronger than the first-endpoint
theorem, and does not assume absence of the bare upper fork. -/
theorem every_fourfold_through_eight_of_unscaled {q k n:ℕ}
    (k1:1≤k) (h:Range q (2^(k+2)) n) (H:Leveled)
    (n8:n≤8*2^(k+2)) (base:Fork 0 (2^k) (4*2^k)) :
    Every H q (2^(k+2)) n := by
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
  have tight:=tight_at_or_below_eight h (h.winner_ok H) n8 AJ JB a4 aJ first lower tail lowerShift
  intro L pr nonempty
  exact (h.all_hits H pr nonempty).mpr fun i mem=>tight i (pr.2 i mem).2

theorem eight_every_through_sixtyfour {q n:ℕ} (h:Range q 8 n) (H:Leveled) (n64:n≤64):
    Every H q 8 n := by
  have base:Fork 0 (2^1) (4*2^1):=by
    simpa [Fork] using GeminiWitnessForwardFirstCase.triple_4_16_256
  exact every_fourfold_through_eight_of_unscaled (k:=1) le_rfl h H n64 base

#print axioms tight_at_or_below_eight
#print axioms every_fourfold_through_eight_of_unscaled
#print axioms eight_every_through_sixtyfour
end LogicUnity.CrossRepo.DotWitnessForkRecord
