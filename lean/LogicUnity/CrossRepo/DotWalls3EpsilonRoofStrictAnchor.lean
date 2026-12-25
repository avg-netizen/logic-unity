import LogicUnity.CrossRepo.DotWalls3EpsilonRoofStrictPeriod
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open scoped Ordinal
variable {R:Rows} {n m:ℕ} {L H P A:O}

namespace FullAnchor
theorem shift_strict_period (B:StrictPeriod R n L H P) (F:FullAnchor R n L H A m) (k:ℕ):
    FullAnchor R n L H (P*(k:O)+A) m:=by
  let Z:=P*(k:O)
  have pos:0<Z+A:=F.pos.trans_le le_add_self
  have profile:CrossProfile R n (Z+A) H:=by
    refine ⟨fun x hx y hy yh=>⟨?_,fun T=>(rowsN_laws1 B.base.hR B.base.n1).between T (hx.le.trans hy) yh⟩,?_⟩
    · intro T
      rcases lt_or_ge x Z with low|high
      · exact B.cross_mul k x low y ((lt_add_of_pos_right _ F.pos).trans_le hy) T
      · obtain ⟨a,rfl⟩:=exists_add_of_le high
        obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans hy)
        have al:a<A:=(add_lt_add_iff_left _).1 hx
        have bl:A≤b:=(add_le_add_iff_left _).1 hy
        have bh:b≤H:=(add_le_add_iff_left _).1 (yh.trans_eq (B.absorb_mul k).symm)
        have rel:=(F.profile.one a al b bl bh).1 ((B.shift_mul k (al.le.trans bl) le_rfl B.base.n1).1 T)
        have out: R 1 (Z+a) (Z+H):=(B.shift_mul k (rowsN_le B.base.hR B.base.n1 rel) le_rfl B.base.n1).2 rel
        rwa [B.absorb_mul k] at out
    · intro x hx y hy T
      rcases lt_or_ge x Z with low|high
      · exact B.cut_mul k x low y ((lt_add_of_pos_right Z F.pos).trans_le hy) T
      · obtain ⟨a,rfl⟩:=exists_add_of_le high
        obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans hy)
        have al:a<A:=(add_lt_add_iff_left _).1 hx
        have bl:A≤b:=(add_le_add_iff_left _).1 hy
        exact F.profile.two a al b bl ((B.shift_mul k (al.le.trans bl) (by decide) B.base.hn).1 T)
  have reach:R 1 (Z+A) H:=by
    have out: R 1 (Z+A) (Z+H):=(B.shift_mul k (rowsN_le B.base.hR B.base.n1 F.reach) le_rfl B.base.n1).2 F.reach
    rwa [B.absorb_mul k] at out
  have shift (a b:O) (ab:a≤b) (j:ℕ) (j1:1≤j) (jn:j≤n):
      R j (Z+A+a) (Z+A+b)↔R j (A+a) (A+b):=by
    rw [add_assoc,add_assoc];exact B.shift_mul k ((add_le_add_iff_left _).2 ab) j1 jn
  refine ⟨pos,profile,reach,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro b hb
      simpa using (shift 0 b zero_le 1 le_rfl B.base.n1).2 (by simpa using F.closed.reach b hb)
    · intro t tp tm
      simpa using (shift 0 (L*(t:O)) zero_le 2 (by decide) B.base.hn).2 (by simpa using F.closed.targets t tp tm)
    · intro b bp bl T
      exact F.closed.only b bp bl (by simpa using (shift 0 b zero_le 2 (by decide) B.base.hn).1 (by simpa using T))
    · intro b bp j j3 jn T
      exact F.closed.no3 b bp j j3 jn (by simpa using (shift 0 b zero_le j (by omega) jn).1 (by simpa using T))
    · intro t tp tm T
      have v:=shift (L*(t:O)) (L*(t:O)+1) le_self_add 1 le_rfl B.base.n1
      exact F.closed.stop t tp tm (by simpa only [←add_assoc] using v.1 (by simpa only [←add_assoc] using T))
    · intro t tm a b ab bL guard j j1 jn
      have v:=shift (L*(t:O)+a) (L*(t:O)+b) ((add_le_add_iff_left _).2 ab) j j1 jn
      simpa only [←add_assoc] using v.trans (by simpa only [←add_assoc] using F.closed.shift t tm a b ab bL guard j j1 jn)
    · intro a b ab b0;exact False.elim (not_lt_zero b0)
  · intro b bp T
    exact F.only b bp (by simpa using (shift 0 b zero_le 2 (by decide) B.base.hn).1 (by simpa using T))
  · intro a b ab guard j j1 jn
    have v:=shift (L*(m:O)+a) (L*(m:O)+b) ((add_le_add_iff_left _).2 ab) j j1 jn
    simpa only [←add_assoc] using v.trans (by simpa only [←add_assoc] using F.tail a b ab guard j j1 jn)

theorem strict_period_fit (B:StrictPeriod R n L H P) (cap:A+L*(m:O)≤P) (k:ℕ) {a:O}
    (al:a<L*(m:O)+P*ω):P*(k:O)+A+a<P*ω:=by
  rcases lt_or_ge a (L*(m:O)) with low|high
  · have h:P*(k:O)+A+a<P*(k:O)+P:=by
      rw [add_assoc]
      exact (add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 low).trans_le cap)
    exact h.trans (by rw [←mul_succ_right P k];exact B.period_lt _)
  · obtain ⟨b,rfl⟩:=exists_add_of_le high
    have bl:b<P*ω:=(add_lt_add_iff_left _).1 al
    obtain ⟨t,ht⟩:=lt_mul_nat bl
    have h:P*(k:O)+A+(L*(m:O)+b)<P*(k:O)+P+P*(t:O):=by
      rw [←add_assoc,add_assoc (P*(k:O)) A]
      exact add_lt_add_of_le_of_lt (add_le_add_right cap _) ht
    rw [←mul_succ_right P k,←mul_add,←Nat.cast_add] at h
    exact h.trans (B.period_lt _)


#print axioms shift_strict_period
#print axioms strict_period_fit
end FullAnchor
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
