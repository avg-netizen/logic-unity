import LogicUnity.CrossRepo.RealizeTapePointwisePrice

namespace LogicUnity.CrossRepo.DotWitnessRaisedBand
open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise

/-- Every strict interior point of an aligned additive dyadic interval
is the middle of a triple entirely inside that interval. -/
theorem inside_triple {p k c:ℕ} (d:2^k∣p) (l:p<c) (u:c<p+2^k):
    ∃ a b,p≤a ∧ a<c ∧ c<b ∧ b≤p+2^k ∧ Triple a c b:=by
  induction k generalizing p with
  | zero=>simp at u;omega
  | succ k ih=>
    have small:2^k∣p:=(pow_dvd_pow 2 (Nat.le_succ _)).trans d
    have pos:=Nat.two_pow_pos k
    have eq:2^(k+1)=2^k+2^k:=by rw [pow_succ,Nat.mul_two]
    rcases lt_trichotomy c (p+2^k) with lc|ec|gc
    · obtain ⟨a,b,e,f,g,w,t⟩:=ih small l lc
      exact ⟨a,b,e,f,g,by omega,t⟩
    · subst c
      exact ⟨p,p+2^(k+1),le_rfl,by omega,by omega,le_rfl,(Slide.divides d).jump⟩
    · obtain ⟨a,b,e,f,g,w,t⟩:=ih (dvd_add small (dvd_refl _)) gc (by omega)
      exact ⟨a,b,by omega,f,g,by omega,t⟩

/-- A positive source strictly below the aligned start cannot realize
the lower triple: it would begin a forbidden longer return chain. -/
theorem no_source_below {q k c:ℕ} (qd:2^(k+3)∣q)
    (c0:0<c) (cl:c<2^q)
    (t:Triple c (2^(q+2^(k+1))) (2^(q+2^(k+1)+2^(k+1)))):False:=by
  let b:=c.log2
  have p:=Nat.log2_self_le c0.ne'
  have u:c<2^(b+1):=Nat.lt_log2_self
  have bq:b<q:=exp_lt (p.trans_lt cl)
  have bw:2^b+2^b≤2^(q+2^(k+1)):=by
    rw [←Nat.mul_two,←pow_succ]
    exact pow_le ((Nat.succ_le_of_lt bq).trans (Nat.le_add_right _ _))
  have BR:2^(q+2^(k+1))<2^(q+2^(k+1)+2^(k+1)):=pow_lt (by have:=Nat.two_pow_pos (k+1);omega)
  have round:=t.back_interval (dvd_refl (2^b)) p (by rw [←Nat.mul_two,←pow_succ];exact u) bw BR
  have qsmall:2^(k+1)∣q:=(pow_dvd_pow 2 (by omega)).trans qd
  have ret:Returns (2^(q+2^(k+1)+2^(k+1))) (2^(q+2^(k+1))):=
    (Scale.divides (dvd_add qsmall (dvd_refl _))).returns
  have all:Returns (2^(q+2^(k+1)+2^(k+1))) (2^b):=
    .step (pow_lt (by omega)) round ret
  have e:=all.exp_dvd (n:=k+2) (by rw [pow_succ _ (k+1)];omega)
  -- exp_dvd requires twice the endpoint's remaining alignment.
  have big:2^(k+3)∣q+2^(k+1)+2^(k+1):=e
  have rem:2^(k+3)∣2^(k+1)+2^(k+1):=(Nat.dvd_add_iff_right qd).mpr (by simpa [Nat.add_assoc] using big)
  have le:=Nat.le_of_dvd (by have:=Nat.two_pow_pos (k+1);omega) rem
  have two:=Nat.two_pow_pos (k+1)
  have e1:2^(k+3)=4*2^(k+1):=by rw [pow_succ _ (k+2),pow_succ _ (k+1)];omega
  rw [e1] at le
  omega

/-- The critical source cannot be strictly between A and 2A:
transport an interior triple to a too-small third point. -/
theorem no_source_between {q k c:ℕ}
    (cl:2^q<c) (cu:c<2^q+2^q)
    (t:Triple c (2^(q+2^(k+1))) (2^(q+2^(k+1)+2^(k+1)))):False:=by
  let B:=2^(q+2^(k+1))
  let R:=2^(q+2^(k+1)+2^(k+1))
  let N:=R+1
  have dpos:2≤2^(k+1):=by change 2^1≤2^(k+1);exact pow_le (by omega)
  have twoAlt:2^q+2^q<B:=by rw [←Nat.mul_two,←pow_succ];exact pow_lt (by omega)
  have BR:B<R:=pow_lt (by omega)
  obtain ⟨f,fs,fa,fb⟩:=(triple_iff (N:=N) (cu.trans (twoAlt.trans (BR.trans (Nat.lt_succ_self _))))
    (BR.trans (Nat.lt_succ_self _)) (Nat.lt_succ_self _)).mp t
  obtain ⟨a,b,al,ac,cb,bu,h⟩:=inside_triple (dvd_refl (2^q)) cl cu
  have bB:b<B:=bu.trans_lt twoAlt
  have move:actN N f b<R:=(actN_strict_active bB
    ((actN_mono N f bB.le).trans_lt (fb.trans_lt (Nat.lt_succ_self _)))).trans_eq fb
  have mid:B<actN N f b:=fa.symm.trans_lt (actN_strict_active cb
    (fa.trans_lt (BR.trans (Nat.lt_succ_self _))))
  have tr:=h.transport ac cb (bB.trans (BR.trans (Nat.lt_succ_self _))) (move.trans (Nat.lt_succ_self _))
  rw [actN_fix (ac.trans_eq fs.symm),fa] at tr
  have au:a<2^(q+1):=by rw [pow_succ,Nat.mul_two];exact ac.trans cu
  have cost:=tr.price (b:=q) (k:=k) mid al au
    (pow_le (by rw [pow_succ _ k];omega))
  have low:=cost.1
  have e:2^(q+2^(k+2))=R:=by dsimp [R];rw [pow_succ _ (k+1)];congr 1;omega
  exact move.not_ge (e ▸ low)

/-- All alternative positive sources in the lower triple band imply the
preceding dyadic fork. The source A itself is excluded by hypothesis. -/
theorem second_source_midpoint {q k c:ℕ} (qd:2^(k+3)∣q)
    (c0:0<c) (cb:c<2^(q+2^(k+1))) (neq:c≠2^q)
    (t:Triple c (2^(q+2^(k+1))) (2^(q+2^(k+1)+2^(k+1)))):
    Triple (2^(q+2^k)) (2^(q+2^(k+1))) (2^(q+2^(k+1)+2^(k+1))) := by
  have a:c>2^q:=lt_of_le_of_ne (le_of_not_gt fun l=>no_source_below qd c0 l t) neq.symm
  have two:2^q+2^q≤c:=le_of_not_gt fun u=>no_source_between a u t
  let b:=c.log2
  have bl:2^b≤c:=Nat.log2_self_le c0.ne'
  have bu:c<2^(b+1):=Nat.lt_log2_self
  have qb:q<b:=by
    have z:2^(q+1)≤c:=by rw [pow_succ,Nat.mul_two];exact two
    have h:=exp_lt (z.trans_lt bu)
    omega
  have bb:b<q+2^(k+1):=exp_lt (bl.trans_lt cb)
  have BR:2^(q+2^(k+1))<2^(q+2^(k+1)+2^(k+1)):=pow_lt (by have:=Nat.two_pow_pos (k+1);omega)
  have bw:2^b+2^b≤2^(q+2^(k+1)):=by
    rw [←Nat.mul_two,←pow_succ];exact pow_le (by omega)
  have round:=t.back_interval (dvd_refl (2^b)) bl (by rw [←Nat.mul_two,←pow_succ];exact bu) bw BR
  have qsmall:2^(k+1)∣q:=(pow_dvd_pow 2 (by omega)).trans qd
  have mid:q+2^k≤b:=by
    by_contra! l
    have bad:3*(q+2^(k+1))≤2*b+(q+2^(k+1)+2^(k+1)):=
      (Scale.divides qsmall).tripling qb l.le (by rw [pow_succ];omega) (by have:=Nat.two_pow_pos (k+1);omega) round
    rw [pow_succ _ k] at bad
    omega
  have midDiv:2^k∣q+2^k:=dvd_add ((pow_dvd_pow 2 (by omega)).trans qd) (dvd_refl _)
  exact round.back_exp midDiv mid (by rw [pow_succ] at bb;omega)
    (pow_le (by rw [pow_succ];omega)) BR

theorem second_source_iff {q k:ℕ} (qd:2^(k+3)∣q) :
    (∃ c,0<c ∧ c<2^(q+2^(k+1)) ∧ c≠2^q ∧
      Triple c (2^(q+2^(k+1))) (2^(q+2^(k+1)+2^(k+1)))) ↔
    Triple (2^(q+2^k)) (2^(q+2^(k+1))) (2^(q+2^(k+1)+2^(k+1))) := by
  constructor
  · rintro ⟨c,pos,lt,ne,t⟩
    exact second_source_midpoint qd pos lt ne t
  · intro t
    have d := Nat.two_pow_pos k
    refine ⟨2^(q+2^k),Nat.two_pow_pos _,pow_lt (by rw [pow_succ];omega),?_,t⟩
    exact (pow_lt (by omega : q<q+2^k)).ne'

#print axioms second_source_iff
#print axioms inside_triple
#print axioms no_source_below
#print axioms no_source_between
#print axioms second_source_midpoint
end LogicUnity.CrossRepo.DotWitnessRaisedBand
