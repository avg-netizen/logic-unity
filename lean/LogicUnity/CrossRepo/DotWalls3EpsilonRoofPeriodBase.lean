import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPeriodStep
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw Walls3LaneMin1Source
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
namespace LongBase
theorem full0 (B:LongBase R n L H):FullAnchor R n L H L 0:=by
  have notwo:∀ b>0,¬R 2 L (L+b):=fun b bp T=>not_min1_of_rowTwo B.base.hR B.base.hn (lt_add_of_pos_right _ bp) T B.base.m
  have profile:CrossProfile R n L H:=by simpa using B.anchor0_profile 0
  refine ⟨B.base.pos,profile,B.one,?_,fun b bp T=>False.elim (notwo b bp T),?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro b h;simp at h
    · intro k kp km;omega
    · intro b bp h;simp at h
    · intro b bp j j3 jn T
      exact notwo b bp (rowsN_mono B.base.hR (by decide) (by omega) jn T)
    · intro k kp km;omega
    · intro k km;omega
    · intro a b ab b0;exact False.elim (not_lt_zero b0)
  · intro a b ab guard j j1 jn
    have ap:0<a:=guard.resolve_left (by simp)
    simpa using min1_shiftN_iff B.base.hR B.base.hn B.base.m ap ab j1 jn

theorem full1 (B:LongBase R n L H):FullAnchor R n L H (L*ω) 1:=by
  have pos:=B.base.pos.trans B.base.L_lt_top
  have profile:CrossProfile R n (L*ω) H:=by simpa using B.anchor1_profile 0
  have only:∀ b>0,R 2 (L*ω) (L*ω+b)→∃ k:ℕ,0<k∧k≤1∧b=L*(k:O):=by
    intro b bp T
    rcases lt_trichotomy b L with low|eq|high
    · exact False.elim (B.base.no_short b bp low T)
    · exact ⟨1,by decide,le_rfl,by simpa using eq⟩
    · exact False.elim (no_second_top_target B.base ((add_lt_add_iff_left _).2 high) T)
  have no3:∀ b>0,∀ j,3≤j→j≤n→¬R j (L*ω) (L*ω+b):=by
    intro b bp j j3 jn T
    obtain ⟨x,_,xq,rel⟩:=R3FirstLaws.third_source_rowTwo_cofinal B.base.hR B.base.n1 B.base.hn (j3.trans jn)
      (lt_add_of_pos_right _ bp) (rowsN_mono B.base.hR (by decide) j3 jn T) 0 pos
    exact profile.two _ xq _ le_rfl rel
  refine ⟨pos,profile,B.omega,?_,only,?_⟩
  · refine ⟨?_,?_,?_,no3,?_,?_,?_⟩
    · intro b h
      exact B.base.top_step b (by simpa using h.le)
    · intro k kp km
      have e:k=1:=by omega
      subst k;simpa using B.base.rowTwo_top
    · intro b bp bl T;exact only b bp T
    · intro k kp km
      have e:k=1:=by omega
      subst k;simpa using cap_no_successor B.base
    · intro k km a b ab bL guard j j1 jn
      have e:k=0:=by omega
      subst k
      have ap:0<a:=guard.resolve_left (by simp)
      simpa using B.base.shift_top ap ab bL j1 jn
    · intro a b ab b0;exact False.elim (not_lt_zero b0)
  · intro a b ab guard j j1 jn
    simpa using global_postcap_shift B.base ab j1 jn

theorem as_period (B:LongBase R n L H):ForkPeriod R n L H (L*ω+L) 1:=by
  refine ⟨⟨B.base,B.one,B.greatest,B.base.L_lt_top.le.trans le_self_add,B.absorb,?_ ,no_rowTwo_across_cap_global B.base,?_⟩,?_,?_⟩
  · intro a b ab j j1 jn;exact global_postcap_shift B.base ab j1 jn
  · intro x hx T;exact B.period_reaches hx T
  · intro m hm
    rcases m.eq_zero_or_pos with z|p
    · subst m;exact ⟨L,by simpa using B.base.L_lt_top.le.trans (show L*ω≤L*ω+L from le_self_add),B.full0⟩
    · have z:m=1:=by omega
      subst m;exact ⟨L*ω,by simp,B.full1⟩
  · intro x xp T FF
    obtain ⟨f,mono,fr⟩:=FF
    exact period_fork_impossible B.base xp T (fr 0).1 (mono (by decide : (0:Fin 2)<1)) (fr 0).2 (fr 1).2

#print axioms full0
#print axioms full1
#print axioms as_period
end LongBase
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
