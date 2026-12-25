import LogicUnity.CrossRepo.DotWalls3EpsilonRoofFiniteExact
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence DotWallsPositiveCode RoadWalls3EpsLaw
open scoped Ordinal
variable {n:ℕ}
local notation "S" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB S C
local notation "w" => lhB S C

theorem least_missing_index_all_finite (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall S n H):
    ∃ i < I,w i=H∧∀ r:ℕ,FiniteMarker r i:=by
  have hR:presents (·≤n) false S:=presents_canon _ _
  have one:1≤n:=by omega
  obtain ⟨i,hi,eq,fix⟩:=least_missing_index_epsilon_fixed hn hH bad
  have earlier:∀ j < i,w j∈canonicalRange n:=by
    intro j ji
    rw [←posMinSet_eq_canonicalRange one hR]
    exact bad.2.2 _ (eq ▸ lhB_strictMono ji hi) (lhB_wall (ji.trans hi))
  refine ⟨i,hi,eq,?_⟩
  intro r
  induction r with
  | zero=>simpa [FiniteMarker] using fix
  | succ r ih=>
    apply finiteMarker_self.1
    by_contra! no
    obtain ⟨d,di,HD,ND⟩:=markDepth_below ih no
    have pos:=(finite_stage_depth_exact hn r d di hi earlier HD ND).2
    apply bad.2.1
    rw [←eq,posMinSet_eq_canonicalRange one hR];exact pos

#print axioms least_missing_index_all_finite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
