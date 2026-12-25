import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitPeriod
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
namespace LimitPeriods
theorem mul_lt (B:LimitPeriods R n L H) (m:ℕ):L*(m:O)< limitRoot L:=by
  induction m with
  | zero=>simpa using B.pos
  | succ m ih=>rw [mul_succ_right];exact B.add_lt ih B.LQ

theorem builder (B:LimitPeriods R n L H) (r:ℕ):MultiBuilder R n L H (limitRoot L) r:=by
  refine ⟨B.base,(B.all 0).period.one,(B.all 0).period.greatest,B.LQ.le,B.QH,B.profile,B.incoming,?_⟩
  intro m mr b bQ
  obtain ⟨j,hj⟩:=B.cofinal bQ
  let k:=max j m
  let P:=finitePeriod L k
  have K:=B.all k
  have bP:b < P:=hj.trans_le (B.strictMono.monotone (le_max_left _ _))
  obtain ⟨A,cap,F⟩:=K.anchors m (by dsimp [k];omega)
  have G:=F.shift_period K.period 1
  let Z:=P+A
  have zEq:P*(1:ℕ)+A=Z:=by simp [Z]
  have zQ:Z < limitRoot L:=B.add_lt (B.period_lt k) ((le_self_add.trans cap).trans_lt (B.period_lt k))
  have fit:∀ a < L*(m:O)+limitRoot L,Z+a < limitRoot L:=by
    intro a ha
    apply B.add_lt zQ
    rcases lt_or_ge a (L*(m:O)) with low|high
    · exact low.trans (B.mul_lt m)
    · obtain ⟨c,rfl⟩:=exists_add_of_le high
      exact B.add_lt (B.mul_lt m) ((add_lt_add_iff_left _).1 ha)
  have G':FullAnchor R n L H Z m:=by simpa only [Nat.cast_one,mul_one] using G
  exact ⟨Z,bP.trans_le le_self_add,G'.profile,G'.open_frame B.base.hR B.base.hn (fun a ha=>(fit a ha).le.trans B.QH),fit⟩

theorem all_frames (B:LimitPeriods R n L H) (m:ℕ):MultiFrame R n L (limitRoot L) m 0:=
  (B.builder m).frame_all m (by omega)

theorem all_targets (B:LimitPeriods R n L H) (m:ℕ) (mp:0 < m):R 2 (limitRoot L) (limitRoot L+L*(m:O)):=
  (B.all_frames m).targets m mp le_rfl

theorem finite_targets_only (B:LimitPeriods R n L H) {a:O} (ap:0 < a) (aL:a < L*ω)
    (T:R 2 (limitRoot L) (limitRoot L+a)):
    ∃ m:ℕ,0 < m∧a=L*(m:O):=by
  obtain ⟨m,hm⟩:=lt_mul_nat aL
  obtain ⟨k,kp,km,eq⟩:=(B.all_frames m).only a ap (by simpa using hm) T
  exact ⟨k,kp,eq⟩

#print axioms builder
#print axioms all_targets
#print axioms finite_targets_only
end LimitPeriods

variable {n:ℕ}
local notation "S" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

theorem limit_periods_of_common_fixed (hn:2≤n) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (fix:∀ r:ℕ,FiniteMarker r i):
    LimitPeriods S n (k i) (w i):=
  ⟨fun r=>finite_period_supply hn r i hi earlier (fix r)⟩

#print axioms limit_periods_of_common_fixed
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
