import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPeriodCount
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open scoped Ordinal
variable {R:Rows} {n r:ℕ} {L H P:O}
namespace ForkPeriod
noncomputable def nextCap (L P:O) (r:ℕ):O:=P*ω+L*((r+1:ℕ):O)

theorem next_anchor (B:ForkPeriod R n L H P r):FullAnchor R n L H (P*ω) (r+1):=by
  have M:=B.builder
  have F:=M.frame_all (r+1) le_rfl
  refine ⟨M.pos,M.profile,B.period.omega_reach,F,?_,?_⟩
  · intro b bp T
    rcases lt_trichotomy b (L*((r+1:ℕ):O)) with low|eq|high
    · exact F.only b bp (by simpa using low) T
    · exact ⟨r+1,by omega,le_rfl,eq⟩
    · exact False.elim (M.no_extra_target B.no_universal ((add_lt_add_iff_left _).2 high) T)
  · intro a b ab guard j j1 jn;exact M.global_shift B.no_universal ab j1 jn

theorem next_period (B:ForkPeriod R n L H P r) (absorb:nextCap L P r+H=H):
    ForkPeriod R n L H (nextCap L P r) (r+1):=by
  have M:=B.builder
  have F:=M.frame_all (r+1) le_rfl
  have cap:P≤nextCap L P r:=(Ordinal.le_mul_left P omega0_pos).trans le_self_add
  have qcap:P*ω≤nextCap L P r:=le_self_add
  have U:=B.next_anchor
  refine ⟨⟨B.period.base,B.period.one,B.period.greatest,B.period.LP.trans cap,absorb,?_ ,?_,?_⟩,?_,?_⟩
  · intro a b ab j j1 jn;exact M.global_shift B.no_universal ab j1 jn
  · exact M.global_cut B.no_universal
  · intro x hx T
    rcases lt_trichotomy x (P*ω) with low|eq|high
    · have rel: R 1 x (P*ω):=(rowsN_laws1 B.period.base.hR B.period.base.n1).between T low.le qcap
      exact (B.period.omega_profile.one x low _ le_rfl B.period.omega_bound).1 rel
    · exact eq ▸ B.period.omega_reach
    · exact False.elim (M.closed_inner_no_reach F high hx T)
  · intro m mm
    rcases lt_or_ge r m with high|low
    · have e:m=r+1:=by omega
      subst m;exact ⟨P*ω,le_rfl,U⟩
    · obtain ⟨A,fit,Fr⟩:=B.anchors m low
      exact ⟨A,fit.trans cap,Fr⟩
  · intro x hx T FF
    rcases lt_trichotomy x (P*ω) with low|eq|high
    · have rel: R 1 x (P*ω):=(rowsN_laws1 B.period.base.hR B.period.base.n1).between T low.le qcap
      exact B.below_omega_count low rel (ForkAt.mono (by omega) FF)
    · exact U.no_more (eq ▸ FF)
    · exact M.closed_inner_no_reach F high hx T

#print axioms next_anchor
#print axioms next_period
end ForkPeriod
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
