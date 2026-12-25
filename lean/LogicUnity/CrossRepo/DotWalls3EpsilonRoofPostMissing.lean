import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostExact
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence DotWallsPositiveCode RoadWalls3EpsLaw
open scoped Ordinal
variable {n:ℕ}
local notation "R" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C

theorem least_missing_index_all_post (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall R n H):
    ∃ i < I,w i=H∧∀ r:ℕ,PostMarker r i:=by
  have hR:presents (·≤n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  obtain ⟨i,hi,eq,fix⟩:=least_missing_index_phiOmega_fixed hn hH bad
  have earlier:∀ j < i,w j∈canonicalRange n:=by
    intro j ji
    rw [←posMinSet_eq_canonicalRange one hR]
    exact bad.2.2 _ (eq ▸ lhB_strictMono ji hi) (lhB_wall (ji.trans hi))
  refine ⟨i,hi,eq,?_⟩
  intro r
  induction r with
  | zero=>simpa [PostMarker] using fix
  | succ r ih=>
    apply postMarker_self.1
    by_contra! no
    obtain ⟨d,di,HD,ND⟩:=markDepth_below ih no
    have pos:=(post_stage_depth_exact hn r d di hi earlier HD ND).2
    apply bad.2.1
    rw [←eq,posMinSet_eq_canonicalRange one hR];exact pos

def SecondCommonMarker (i:O):Prop:=∀ r:ℕ,PostMarker r i

theorem secondCommonMarker_common {i:O} (H:SecondCommonMarker i):CommonMarker i:=by
  have fix:veblen ω i=i:=by simpa [PostMarker] using H 0
  exact (commonMarker_range i).2 ⟨i,fix⟩

theorem secondCommonMarker_range (i:O):SecondCommonMarker i↔∃ a:O,veblen (ω*2) a=i:=by
  have p:0<(ω:O)*2:=mul_pos omega0_pos (by norm_num)
  rw [←show i∈Set.range (veblen (ω*2))↔∃ a:O,veblen (ω*2) a=i from Iff.rfl,mem_range_veblen p.ne']
  constructor
  · intro H b bw
    rcases lt_or_ge b ω with low|high
    · exact (mem_range_veblen omega0_pos.ne').1 ((commonMarker_range i).1 (secondCommonMarker_common H)) b low
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      have ee:(ω:O)*2=ω+ω:=by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      have al:a < ω:=(add_lt_add_iff_left ω).1 (ee ▸ bw)
      obtain ⟨r,eq⟩:=Ordinal.lt_omega0.1 al
      rw [eq];exact H r
  · intro H r
    exact H _ ((add_lt_add_iff_left _).2 (natCast_lt_omega0 r) |>.trans_eq (by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]))

theorem secondCommonMarker_self {i:O}:MarkDepth SecondCommonMarker i i↔veblen (ω*2) i=i:=by
  constructor
  · intro H
    exact mark_self_fixed (isNormal_veblen (ω*2)) secondCommonMarker_range
      (commonMarker_epsilon (secondCommonMarker_common (markDepth_mark H))) H
  · intro H
    have mark:SecondCommonMarker i:=(secondCommonMarker_range i).2 ⟨i,H⟩
    exact (mark_self_iff_fixed (isNormal_veblen (ω*2)) secondCommonMarker_range
      (commonMarker_epsilon (secondCommonMarker_common mark))).2 H

theorem least_missing_index_phiOmegaDouble_range (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall R n H):
    ∃ i < I,w i=H∧i∈Set.range (veblen (ω*2)):=by
  obtain ⟨i,hi,eq,fix⟩:=least_missing_index_all_post hn hH bad
  exact ⟨i,hi,eq,(secondCommonMarker_range i).1 fix⟩

#print axioms least_missing_index_all_post
#print axioms secondCommonMarker_self
#print axioms least_missing_index_phiOmegaDouble_range
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
