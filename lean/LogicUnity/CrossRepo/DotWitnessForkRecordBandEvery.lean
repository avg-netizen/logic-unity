import LogicUnity.CrossRepo.DotWitnessForkRecordBandPrice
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

/-- If a non-tight action stays below the cut through the
penultimate input, its over-half witness is already in the
large-source region, and has a strictly smaller roof. -/
theorem no_hit_bad_large {q d n:ℕ} {H:Leveled} {f:(initial H).A}
    (h:Holds H q d n f) (d3:3≤d)
    (small:(initial H).act f (2^(q+d)-1)<2^(q+(d+d)))
    (bad:¬Tight H q d f) :
    ∃ z'<(initial H).act f (2^(q+d)),
      Cross (4*2^(q+d)) (2^(q+(d+d))) z' := by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  have hgrow:=growth h.zero h.first m
  have gt:2^(q+(m+1)+m)<(initial H).act f (2^(q+m)):=
    hgrow.eq_or_lt.resolve_left (fun e=>bad fun j l=>fill h.zero h.first e.symm (Nat.le_of_lt_succ l))
  have mid_lt:(initial H).act f (2^(q+m))<2^(q+(m+1)+m+1):=by
    have hsub:2^(q+m)≤2^(q+(m+1))-1:=Nat.le_sub_one_of_lt (pow_lt (by omega))
    have hm:=((initial H).act_strictMono f).monotone hsub
    exact hm.trans_lt (by rwa [show q+(m+1)+m+1=q+(m+1+(m+1)) by omega])
  have tr:Triple 0 ((initial H).act f (2^(q+m))) ((initial H).act f (2^(q+(m+1)))):=by
    have t:=carry_triple (jump_pow (q+m)) f
    rwa [h.zero,show q+m+1=q+(m+1) by omega] at t
  obtain ⟨z',u,cross⟩:=over_cross H tr gt mid_lt
  have l:4*2^(q+(m+1))≤(initial H).act f (2^(q+m)):=by
    have a:2^(q+(m+1)+2)≤2^(q+(m+1)+m):=pow_le (by omega)
    rw [pow_add] at a
    norm_num at a
    exact (by simpa only [Nat.mul_comm] using a : 4*2^(q+(m+1))≤2^(q+(m+1)+m)).trans gt.le
  have e:q+(m+1)+m+1=q+(m+1+(m+1)):=by omega
  exact ⟨z',u,by rw [←e];exact cross.lower l⟩

/-- All actual holds are tight below 5d, if there is a two-source
first return edge and the shifted lower fork. This argument works
for the no-hit over-half case as well as a literal cut crossing. -/
theorem tight_under_five {q k n:ℕ} {H:Leveled} {f:(initial H).A}
    (h:Range q (2^(k+2)) n) (w:Holds H q (2^(k+2)) n f)
    (n5:n<5*2^(k+2)) {J a:ℕ}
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
  have roof5:Z<2^(q+5*d):=pow_lt (by omega)
  have roof8:Z<2^(q+8*d):=pow_lt (by omega)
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
    have zz:z<2^(q+5*d):=(u.trans_eq hZ).trans roof5
    have cr:Cross (4*B) R z:=by simpa only [R,Nat.add_assoc] using cross
    exact no_big_cross_below_five h.toFrame q4 lower zz cr
  rcases lt_or_ge ((initial H).act f J) R with low|high
  · have cr:=cross_from tail low large
    have ge:4*B≤(initial H).act f J:=aGrow.trans (((initial H).act_strictMono f).monotone aJ.le)
    have c:Cross (4*B) R Z:=by have t:=cr.lower ge; rwa [hZ] at t
    exact no_big_cross_below_five h.toFrame q4 lower roof5 c
  · have tr:=carry_triple first f
    rw [hB,hZ] at tr
    have yZ:(initial H).act f J<Z:=((initial H).act_strictMono f JB).trans_eq hZ
    have eq: (initial H).act f J=R:=by
      have t:=cut_exact_below_eight h.toFrame q4 le_rfl
        (by simpa only [R,Nat.add_assoc] using BR)
        (by simpa only [R,Nat.add_assoc] using high) yZ roof8 tr
      simpa only [R,Nat.add_assoc] using t
    have sec:=carry_triple second f
    rw [eq,hZ] at sec
    have cR:(initial H).act f a<R:=((initial H).act_strictMono f aJ).trans_eq eq
    have c:Cross (4*B) R Z:=⟨_,aGrow,cR,R,le_rfl,RZ,sec⟩
    exact no_big_cross_below_five h.toFrame q4 lower roof5 c

/-- Uniform extension of the actual forward-preservation theorem
over the whole open band n < 5d for every fourfold gap d built from
an unscaled fork. It is strictly stronger than the first-endpoint
theorem, and does not assume absence of the bare upper fork. -/
theorem every_fourfold_under_five_of_unscaled {q k n:ℕ}
    (k1:1≤k) (h:Range q (2^(k+2)) n) (H:Leveled)
    (n5:n<5*2^(k+2)) (base:Fork 0 (2^k) (4*2^k)) :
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
  have tight:=tight_under_five h (h.winner_ok H) n5 AJ JB a4 aJ first lower tail lowerShift
  intro L pr nonempty
  exact (h.all_hits H pr nonempty).mpr fun i mem=>tight i (pr.2 i mem).2

theorem eight_every_below_forty {q n:ℕ} (h:Range q 8 n) (H:Leveled) (n40:n<40):
    Every H q 8 n := by
  have base:Fork 0 (2^1) (4*2^1):=by
    simpa [Fork] using GeminiWitnessForwardFirstCase.triple_4_16_256
  exact every_fourfold_under_five_of_unscaled (k:=1) le_rfl h H n40 base

#print axioms no_hit_bad_large
#print axioms tight_under_five
#print axioms every_fourfold_under_five_of_unscaled
#print axioms eight_every_below_forty
end LogicUnity.CrossRepo.DotWitnessForkRecord
