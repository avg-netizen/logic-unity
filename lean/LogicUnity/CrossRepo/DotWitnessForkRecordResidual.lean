import LogicUnity.CrossRepo.DotWitnessForkRecordGeometry

set_option maxHeartbeats 800000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised

def AlternativeSource (p n : ℕ) : Prop :=
  ∃ c, 2^p<c ∧ c<2^(p+n) ∧ Triple c (2^(p+n)) (2^(p+n+n))

def RelativeLive (p n J : ℕ) : Prop :=
  ∃ g : LTerm, actN (2^(p+n+n)+1) g (2^p)=2^p ∧
    actN (2^(p+n+n)+1) g J=2^(p+n) ∧
    actN (2^(p+n+n)+1) g (2^(p+n))=2^(p+n+n)

variable {p n J : ℕ}

/-- The relative word is also strictly earlier, not just a witness
with some admissible image of the final anchor. -/
theorem relative_earlier (rB:Returns (2^(p+n)) (2^p))
    (AJ:2^p<J) (JB:J<2^(p+n)) (rel:RelativeLive p n J) :
    EarlierLive (2^(p+n)) (2^(p+n+n)) (2^p) := by
  obtain ⟨g,ga,gj,gb⟩:=rel
  let A:=2^p
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let N:=R+1
  have AB:A<B:=AJ.trans JB
  have n0:0<n:=by have h:=exp_lt AB;omega
  have BR:B<R:=pow_lt (by omega)
  have BN:B<N:=BR.trans (Nat.lt_succ_self _)
  have A0:0<A:=Nat.two_pow_pos _
  have sA:A<sigN N g:=by
    by_contra! sa
    have h:=AppFiniteSourceSupply.moves_active sa (AB.trans BN)
    exact h.ne ga.symm
  have sB:sigN N g<B:=by
    by_contra! sb
    have h:=actN_fix (JB.trans_le sb)
    exact JB.ne (h.symm.trans gj)
  have z:actN N g 0=0:=actN_fix (A0.trans sA)
  have l:=small_band rB g sB (by rw [z];exact Nat.two_pow_pos _)
    (gb.trans_lt (Nat.lt_succ_self _)) gb.le
  let x:=evalL N g
  have xx:evalL N g=evalL R g:=unchanged (sB.trans BR) gb (Nat.lt_succ_self _)
  have xb:x≤2^B:=xx.trans_le l.2
  have xbl:x<2^B:=lt_of_le_of_ne xb (fun e=>by
    have d:2^B∣evalL N g:=by rw [show evalL N g=2^B from e]
    exact sB.not_ge ((sigN_at_table g BN.le).mpr d))
  have xd:2^(A+1)∣x:=(sigN_at_table g (by omega : A+1≤N)).mp sA
  have dd:2^(A+1)∣2^B-x:=Nat.dvd_sub (pow_dvd_pow 2 (by omega)) xd
  have d0:0<2^B-x:=Nat.sub_pos_of_lt xbl
  have m:=Nat.le_of_dvd d0 dd
  have am:2^A<2^(A+1):=pow_lt (Nat.lt_succ_self _)
  exact ⟨g,by change x<2^B-2^A;omega,gb.le⟩

theorem alt_earlier (rB:Returns (2^(p+n)) (2^p)) (alt:AlternativeSource p n) :
    EarlierLive (2^(p+n)) (2^(p+n+n)) (2^p) := by
  obtain ⟨c,ac,cb,t⟩:=alt
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let g:=shiftWord (2^B-2^c-1)
  obtain ⟨_,_,out,num⟩:=canonical_triple rB ((Nat.two_pow_pos _).trans ac) cb t (N:=R+1) le_rfl
  have l:2^(2^p)<2^c:=pow_lt ac
  have u:2^c<2^B:=pow_lt cb
  refine ⟨g,?_,out.le⟩
  change evalL (R+1) g<2^B-2^(2^p)
  rw [show evalL (R+1) g=2^B-2^c from num]
  omega

/-- At a raised band with enough alignment room, no positive source
strictly below its start can send B to R after hitting B. -/
theorem low_source_false (n0:0<n) (room:2*n≤p) (rA:Returns (2^p) 1)
    {c:ℕ} (cp:0<c) (ca:c<2^p)
    (t:Triple c (2^(p+n)) (2^(p+n+n))) : False := by
  let A:=2^p
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let N:=R+1
  have AB:A≤B:=pow_le (by omega)
  have BR:B≤R:=pow_le (by omega)
  have rr:B<R:=pow_lt (by omega)
  obtain ⟨w,s,_,b⟩:=(triple_iff (N:=N) ((ca.trans_le (AB.trans BR)).trans (Nat.lt_succ_self _))
    (rr.trans (Nat.lt_succ_self _)) (Nat.lt_succ_self _)).mp t
  have f0:actN N w 0=0:=actN_fix (cp.trans_eq s.symm)
  have al:actN N w A<R:=(actN_strict_active (pow_lt (by omega : p<p+n))
    ((actN_mono _ _ AB).trans_lt (b.trans_lt (Nat.lt_succ_self _)))).trans_eq b
  have rA' : Returns (2^(0+p)) (2^0):=by simpa using rA
  have al' : actN N w (2^(0+p))<N:=by
    rw [Nat.zero_add]
    change actN N w A<N
    exact al.trans (Nat.lt_succ_self _)
  have l:=rA'.band (p:=0) (n:=p) w f0 (by simpa using (s.trans_lt ca)) al'
  simp only [Nat.zero_add] at l
  exact al.not_ge ((pow_le (show p+n+n≤p+p by omega)).trans l)

/-- Exact characterization of the earlier-record witness in terms of
one alternative critical source or one actual relative three-pin row.
Thus a record is not simply the absence of a second canonical source. -/
theorem earlier_iff_alt_or_relative (p0:0<p) (n2:2≤n) (room:2*n≤p)
    (rA:Returns (2^p) 1) (rA0:Returns (2^p) 0)
    (rB:Returns (2^(p+n)) (2^p))
    (AJ:2^p<J) (JB:J<2^(p+n))
    (first:Triple (2^p) J (2^(p+n)))
    (tail:Returns (2^(p+n)) J) :
    EarlierLive (2^(p+n)) (2^(p+n+n)) (2^p) ↔
    AlternativeSource p n ∨ RelativeLive p n J := by
  constructor
  · intro early
    by_cases alt:AlternativeSource p n
    · exact Or.inl alt
    apply Or.inr
    apply relative_of_earlier_unique p0 n2 (by omega) rA rA0 rB AJ JB first tail _ early
    intro c cp cb t
    rcases lt_trichotomy c (2^p) with l|e|l
    · exact False.elim (low_source_false (by omega) room rA cp l t)
    · exact e
    · exact False.elim (alt ⟨c,l,cb,t⟩)
  · rintro (alt|rel)
    · exact alt_earlier rB alt
    exact relative_earlier rB AJ JB rel

theorem no_relative_of_two_below (AJ:2^p<J) (JB:J<2^(p+n))
    {a:ℕ} (a0:0<a) (aA:a≠2^p) (aJ:a<J)
    (second:Triple a J (2^(p+n)))
    (unique : ∀ c, 0<c → c<2^(p+n) →
      Triple c (2^(p+n)) (2^(p+n+n)) → c=2^p) :
    ¬RelativeLive p n J := by
  rintro ⟨g,ga,gj,gb⟩
  let A:=2^p; let B:=2^(p+n); let R:=2^(p+n+n); let N:=R+1
  have BN:B<N:=(pow_le (by omega : p+n≤p+n+n)).trans_lt (Nat.lt_succ_self _)
  have AN:A<N:=AJ.trans (JB.trans BN)
  have aPos:0<actN N g a:=a0.trans_le (RealizeFiniteObservers.ge _ (aJ.le.trans (JB.le.trans BN.le)))
  have aB:actN N g a<B:=(actN_strict_active aJ
    ((actN_mono _ _ (aJ.le.trans JB.le)).trans_lt (gb.trans_lt (Nat.lt_succ_self _)))).trans_eq gj
  have t:=second.transport aJ JB BN (gb.trans_lt (Nat.lt_succ_self _))
  rw [gj,gb] at t
  have e:=unique _ aPos aB t
  have aa:a=A:=by
    rcases lt_trichotomy a A with l|l|l
    · exact False.elim ((actN_strict_active l (e.trans_lt AN)).ne (e.trans ga.symm))
    · exact l
    · exact False.elim ((actN_strict_active l (ga.trans_lt AN)).ne (ga.trans e.symm))
  exact aA aa

#print axioms relative_earlier
#print axioms alt_earlier
#print axioms low_source_false
#print axioms earlier_iff_alt_or_relative
#print axioms no_relative_of_two_below
end LogicUnity.CrossRepo.DotWitnessForkRecord
