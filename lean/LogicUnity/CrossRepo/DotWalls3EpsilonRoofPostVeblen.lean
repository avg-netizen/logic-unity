import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostDepth
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion RnSignedWallLemma RoadWalls3EpsLaw
open scoped Ordinal
def PostMarker (r:ℕ) (i:O):Prop:=veblen (ω+(r:O)) i=i
noncomputable def postPeriodCap (L:O):ℕ→O
  | 0=>limitCap L
  | r+1=>PostPeriod.nextCap L (postPeriodCap L r) r

theorem postMarker_range (r:ℕ) (i:O):PostMarker r i↔∃ a:O,veblen (ω+((r+1:ℕ):O)) a=i:=by
  have eq:(fun x:O=>veblen (ω+((r+1:ℕ):O)) x)=deriv (veblen (ω+(r:O))):=by
    funext x
    rw [Nat.cast_succ,←add_assoc,veblen_add_one]
  unfold PostMarker
  rw [←mem_range_deriv (isNormal_veblen _),←eq]
  rfl
theorem postMarker_prev {r:ℕ} {i:O} (H:PostMarker (r+1) i):PostMarker r i:=
  (postMarker_range r i).2 ⟨i,H⟩
theorem postMarker_epsilon {r:ℕ} {i:O} (H:PostMarker r i):ω^i=i:=by
  induction r with
  | zero =>
    have eq:veblen ω i=i:=by simpa [PostMarker] using H
    exact commonMarker_epsilon ((commonMarker_range i).2 ⟨i,eq⟩)
  | succ r ih=>exact ih (postMarker_prev H)

theorem postMarker_self {r:ℕ} {i:O}:MarkDepth (PostMarker r) i i↔PostMarker (r+1) i:=by
  constructor
  · intro H
    exact mark_self_fixed (isNormal_veblen (ω+((r+1:ℕ):O))) (postMarker_range r)
      (postMarker_epsilon (markDepth_mark H)) H
  · intro H
    exact (mark_self_iff_fixed (isNormal_veblen (ω+((r+1:ℕ):O))) (postMarker_range r) (postMarker_epsilon H)).2 H

variable {n:ℕ}
local notation "R" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

/-- Uniform finite succession above the first limit Veblen
level. All actual period absorption hypotheses are supplied
by the corresponding marker self-depth. -/
theorem post_period_supply (hn:2≤n) (r:ℕ):PostSupply n r (PostMarker r) (fun L=>postPeriodCap L r):=by
  induction r with
  | zero =>
    intro i hi earlier marker
    have fix:veblen ω i=i:=by simpa [PostMarker] using marker
    exact (limit_periods_of_common_fixed hn hi earlier ((commonMarker_range i).2 ⟨i,fix⟩)).as_post_period
      (common_self_absorb hn hi earlier (commonMarker_self.2 fix))
  | succ r ih=>
    intro i hi earlier marker
    have mark:=postMarker_prev marker
    have B:=ih i hi earlier mark
    have abs:=post_self_absorb hn (fun _ h=>postMarker_epsilon h) ih hi earlier (postMarker_self.2 marker)
    exact B.next_period abs

theorem post_stage_full (hn:2≤n) (r:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:PostMarker r i):
    FullPost R n (k i) (w i) (postPeriodCap (k i) r*ω) (r+1):=
  (post_period_supply hn r i hi earlier H).next_full

theorem post_stage_depth_lower (hn:2≤n) (r:ℕ) {d i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:MarkDepth (PostMarker r) d i):
    postPeriodCap (k i) (r+1)+w d≤w i:=
  post_depth_lower hn (fun _ h=>postMarker_epsilon h) (post_period_supply hn r) di hi earlier H

#print axioms post_period_supply
#print axioms post_stage_full
#print axioms post_stage_depth_lower
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
