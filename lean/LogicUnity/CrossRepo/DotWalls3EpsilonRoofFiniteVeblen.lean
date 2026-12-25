import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPeriodDepth
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open RnGeneralCoreHierarchy RnGeneralKappaRecursion RnSignedWallLemma
open scoped Ordinal

/-- Index r=0 starts at fixed epsilon indices and the first
proper R2 fork. Index r+1 has one additional target. -/
def FiniteMarker (r:ℕ) (i:O):Prop:=veblen ((r+1:ℕ):O) i=i
noncomputable def finitePeriod (L:O):ℕ→O
  | 0=>L*ω+L
  | r+1=>ForkPeriod.nextCap L (finitePeriod L r) (r+1)

theorem finiteMarker_range (r:ℕ) (i:O):FiniteMarker r i↔∃ a:O,veblen (((r+1)+1:ℕ):O) a=i:=by
  have eq:(fun x:O=>veblen (((r+1)+1:ℕ):O) x)=deriv (veblen ((r+1:ℕ):O)):=by
    funext x
    rw [Nat.cast_succ,veblen_add_one]
  unfold FiniteMarker
  rw [←mem_range_deriv (isNormal_veblen _),←eq]
  rfl

theorem finiteMarker_prev {r:ℕ} {i:O} (H:FiniteMarker (r+1) i):FiniteMarker r i:=
  (finiteMarker_range r i).2 ⟨i,H⟩
theorem finiteMarker_epsilon {r:ℕ} {i:O} (H:FiniteMarker r i):ω^i=i:=by
  induction r with
  | zero =>
    have eq:ε_ i=i:=by simpa [FiniteMarker] using H
    exact eq ▸ omega0_opow_epsilon i
  | succ r ih=>exact ih (finiteMarker_prev H)

theorem finiteMarker_self {r:ℕ} {i:O}:MarkDepth (FiniteMarker r) i i↔FiniteMarker (r+1) i:=by
  constructor
  · intro H
    exact mark_self_fixed (isNormal_veblen (((r+1)+1:ℕ):O)) (finiteMarker_range r)
      (finiteMarker_epsilon (markDepth_mark H)) H
  · intro H
    exact (mark_self_iff_fixed (isNormal_veblen (((r+1)+1:ℕ):O)) (finiteMarker_range r) (finiteMarker_epsilon H)).2 H

variable {n:ℕ}
local notation "R" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

/-- Arbitrary finite Veblen stage, obtained by uniform
induction, including the actual ordinal period absorption. -/
theorem finite_period_supply (hn:2≤n) (r:ℕ):PeriodSupply n (r+1) (FiniteMarker r) (fun L=>finitePeriod L r):=by
  induction r with
  | zero =>
    intro i hi earlier marker
    have fix:ε_ i=i:=by simpa [FiniteMarker] using marker
    exact (long_base_of_self_depth hn hi earlier (self_depth_iff_epsilon_fixed.2 fix)).as_period
  | succ r ih=>
    intro i hi earlier marker
    have mark:=finiteMarker_prev marker
    have B:=ih i hi earlier mark
    have abs:=period_self_absorb hn (fun _ h=>finiteMarker_epsilon h) ih hi earlier (finiteMarker_self.2 marker)
    exact B.next_period abs

theorem finite_stage_full_anchor (hn:2≤n) (r:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:FiniteMarker r i):
    FullAnchor R n (k i) (w i) (finitePeriod (k i) r*ω) (r+1+1):=
  (finite_period_supply hn r i hi earlier H).next_anchor

theorem finite_stage_depth_lower (hn:2≤n) (r:ℕ) {d i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:MarkDepth (FiniteMarker r) d i):
    finitePeriod (k i) (r+1)+w d≤w i:=
  period_depth_lower hn (fun _ h=>finiteMarker_epsilon h) (finite_period_supply hn r) di hi earlier H

#print axioms finiteMarker_self
#print axioms finite_period_supply
#print axioms finite_stage_full_anchor
#print axioms finite_stage_depth_lower
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
