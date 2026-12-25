import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSectionAdvance
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H P A A' W d:O}
namespace SectionEq
theorem refl :SectionEq R n A A W:=fun _ _ _ _ _ _ _=>Iff.rfl
theorem symm (F:SectionEq R n A A' W):SectionEq R n A' A W:=fun a b ab bw j j1 jn=>(F a b ab bw j j1 jn).symm
theorem trans {A'':O} (F:SectionEq R n A A' W) (G:SectionEq R n A' A'' W):SectionEq R n A A'' W:=
  fun a b ab bw j j1 jn=>(F a b ab bw j j1 jn).trans (G a b ab bw j j1 jn)
theorem restrict {V:O} (F:SectionEq R n A A' W) (vw:V≤W):SectionEq R n A A' V:=
  fun a b ab bv j j1 jn=>F a b ab (bv.trans vw) j j1 jn
theorem period (B:StrictPeriod R n L H P) (k:ℕ):SectionEq R n (P*(k:O)+A) A W:=by
  intro a b ab bw j j1 jn
  rw [add_assoc,add_assoc];exact B.shift_mul k ((add_le_add_iff_left _).2 ab) j1 jn
end SectionEq
namespace Section
theorem shift_period (B:StrictPeriod R n L H P) (F:Section R n A W H) (k:ℕ):
    Section R n (P*(k:O)+A) W H:=by
  let Z:=P*(k:O)
  have pos:0 < Z+A:=F.Apos.trans_le le_add_self
  have profile:CrossProfile R n (Z+A) H:=by
    refine ⟨fun x hx y hy yh=>⟨?_,fun T=>(rowsN_laws1 B.base.hR B.base.n1).between T (hx.le.trans hy) yh⟩,?_⟩
    · intro T
      rcases lt_or_ge x Z with low|high
      · exact B.cross_mul k x low y ((lt_add_of_pos_right _ F.Apos).trans_le hy) T
      · obtain ⟨a,rfl⟩:=exists_add_of_le high
        obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans hy)
        have al:a < A:=(add_lt_add_iff_left _).1 hx
        have bl:A≤b:=(add_le_add_iff_left _).1 hy
        have bh:b≤H:=(add_le_add_iff_left _).1 (yh.trans_eq (B.absorb_mul k).symm)
        have rel:=(F.profile.one a al b bl bh).1 ((B.shift_mul k (al.le.trans bl) le_rfl B.base.n1).1 T)
        have out: R 1 (Z+a) (Z+H):=(B.shift_mul k (rowsN_le B.base.hR B.base.n1 rel) le_rfl B.base.n1).2 rel
        rwa [B.absorb_mul k] at out
    · intro x hx y hy T
      rcases lt_or_ge x Z with low|high
      · exact B.cut_mul k x low y ((lt_add_of_pos_right Z F.Apos).trans_le hy) T
      · obtain ⟨a,rfl⟩:=exists_add_of_le high
        obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans hy)
        have al:a < A:=(add_lt_add_iff_left _).1 hx
        have bl:A≤b:=(add_le_add_iff_left _).1 hy
        exact F.profile.two a al b bl ((B.shift_mul k (al.le.trans bl) (by decide) B.base.hn).1 T)
  have reach:R 1 (Z+A) H:=by
    have out: R 1 (Z+A) (Z+H):=(B.shift_mul k (rowsN_le B.base.hR B.base.n1 F.reach) le_rfl B.base.n1).2 F.reach
    rwa [B.absorb_mul k] at out
  refine ⟨pos,F.Wpos,profile,reach,?_,?_,?_⟩
  · rw [add_assoc];exact (B.shift_mul k le_self_add le_rfl B.base.n1).2 F.capReach
  · intro b bp j j3 jn T
    exact F.no3 b bp j j3 jn ((B.shift_mul k le_self_add (by omega) jn).1 (by simpa only [←add_assoc] using T))
  · intro x hx xc y cy T
    obtain ⟨a,rfl⟩:=exists_add_of_le (le_self_add.trans hx.le)
    obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans (le_self_add.trans cy.le))
    have ax:A < a:=(add_lt_add_iff_left _).1 hx
    have ac:a≤A+W:=(add_le_add_iff_left _).1 (by simpa only [add_assoc] using xc)
    have cb:A+W < b:=(add_lt_add_iff_left _).1 (by simpa only [add_assoc] using cy)
    exact F.outside _ ax ac _ cb ((B.shift_mul k (ac.trans cb.le) le_rfl B.base.n1).1 T)
end Section
namespace FullSection
theorem shift_period (B:StrictPeriod R n L H P) (F:FullSection R n A W H) (k:ℕ):
    FullSection R n (P*(k:O)+A) W H:=by
  refine ⟨F.stem.shift_period B k,?_,?_⟩
  · intro b bp T
    exact F.noafter b bp ((B.shift_mul k le_self_add (by decide) B.base.hn).1 (by simpa only [←add_assoc] using T))
  · intro a b ab j j1 jn
    have rel:=B.shift_mul k ((add_le_add_iff_left (A+W)).2 ab) j1 jn
    exact (by simpa only [←add_assoc] using rel.trans (F.shift a b ab j j1 jn))
end FullSection
namespace StrictPeriod
theorem section_fit (B:StrictPeriod R n L H P) (cap:A+W≤P) (k:ℕ) {a:O}
    (al:a < W+P*ω):P*(k:O)+A+a < P*ω:=by
  rcases lt_or_ge a W with low|high
  · have h:P*(k:O)+A+a < P*(k:O)+P:=by
      rw [add_assoc];exact (add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 low).trans_le cap)
    exact h.trans (by rw [←mul_succ_right P k];exact B.period_lt _)
  · obtain ⟨b,rfl⟩:=exists_add_of_le high
    have bl:b < P*ω:=(add_lt_add_iff_left _).1 al
    obtain ⟨t,ht⟩:=lt_mul_nat bl
    have h:P*(k:O)+A+(W+b)< P*(k:O)+P+P*(t:O):=by
      rw [←add_assoc,add_assoc (P*(k:O)) A]
      exact add_lt_add_of_le_of_lt (add_le_add_right cap _) ht
    rw [←mul_succ_right P k,←mul_add,←Nat.cast_add] at h
    exact h.trans (B.period_lt _)

theorem section_builder (B:StrictPeriod R n L H P)
    (F:Section R n (P*ω) W H)
    (template:∃ A,A+W≤P∧FullSection R n A W H∧SectionEq R n (P*ω) A W):
    SectionBuilder R n L H (P*ω) W:=by
  refine ⟨B.base,B.one,B.greatest,B.LP.trans (Ordinal.le_mul_left P omega0_pos),B.omega_bound,F,?_⟩
  intro b bQ
  obtain ⟨k,hk⟩:=lt_mul_nat bQ
  obtain ⟨A,cap,T,eq⟩:=template
  exact ⟨P*(k:O)+A,hk.trans_le le_self_add,T.shift_period B k,
    eq.trans (SectionEq.period B k).symm,fun a ha=>B.section_fit cap k ha⟩
end StrictPeriod

#print axioms FullSection.shift_period
#print axioms StrictPeriod.section_builder
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
