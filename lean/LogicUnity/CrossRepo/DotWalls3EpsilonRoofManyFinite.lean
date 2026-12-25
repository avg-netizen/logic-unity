import LogicUnity.CrossRepo.DotWalls3EpsilonRoofManyBase
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {n q p m:ℕ} {D:PosDemand n q} {E:PosDemand n p}
local notation "R" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

theorem finite_period_many_inside (hn:2≤n) (r:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (marker:FiniteMarker r i)
    (count:r+1≤m) {s v x z t:O} (sL:s < k i)
    (min:IsPosMinOf R n p E v) (T:ManyGlued R n q p D E m x z t)
    (tt:t≤finitePeriod (k i) r+s):
    ∃ x' z' t',t'< k i∧ManyGlued R n q p D E m x' z' t' := by
  induction r generalizing x z t s with
  | zero=>
    have B:=epsilon_base hn hi (finiteMarker_epsilon marker) earlier
    exact manyGlue_base_all B sL (by omega) T tt
  | succ r ih=>
    have marker':=finiteMarker_prev marker
    have P:=finite_period_supply hn r i hi earlier marker'
    rcases lt_or_ge x (finitePeriod (k i) r*ω) with low|high
    · obtain ⟨x',z',t',tl,U⟩:=P.many_inside_period (by omega : r+1+1≤m+1) T low
      exact ih marker' (by omega) P.period.base.pos U (by simpa using tl.le)
    · exact P.next_anchor.many_inside P.period.base (by omega) (by omega) sL (Or.inl (by omega)) min T high tt

theorem finite_next_many_inside (hn:2≤n) (r:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (marker:FiniteMarker r i)
    (count:r+1≤m) {s v x z t:O} (sL:s < k i)
    (block:r+2 < m+1∨s < v) (min:IsPosMinOf R n p E v)
    (T:ManyGlued R n q p D E m x z t) (tt:t≤finitePeriod (k i) (r+1)+s):
    ∃ x' z' t',t'< k i∧ManyGlued R n q p D E m x' z' t' := by
  have P:=finite_period_supply hn r i hi earlier marker
  rcases lt_or_ge x (finitePeriod (k i) r*ω) with low|high
  · obtain ⟨x',z',t',tl,U⟩:=P.many_inside_period (by omega : r+1+1≤m+1) T low
    exact finite_period_many_inside hn r hi earlier marker count P.period.base.pos min U (by simpa using tl.le)
  · exact FullAnchor.many_inside P.period.base P.next_anchor (by omega) (by omega) sL block min T high tt

#print axioms finite_period_many_inside
#print axioms finite_next_many_inside
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
