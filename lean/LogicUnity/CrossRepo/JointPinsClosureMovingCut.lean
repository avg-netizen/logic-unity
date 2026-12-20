import LogicUnity.CrossRepo.JointPinsClosureOpenBand

/-!
# A moving input with no incoming age and open control
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}

structure MovingCut (q d a p c t δ b r u w : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  prior : PriorPassages (fun _ _ => True) q d t δ
  least : LeastObstructionBound δ
  first : Motion (o) p d a
  layer : LayerEnd a b
  next : Motion (o) r d b
  lower : b ≤ u
  low : u ≤ c
  step : u ⋖ w
  motion : Motion (o) w d u
  clear : ∀ z < u, ¬Age a z u
  actions : OpenActions a u

theorem BeforeCap.moving (D : BeforeCap hreg q d a p c t δ b r u w v) :
    MovingCut hreg q d a p c t δ b r u w :=
  ⟨D.band,D.stuck,D.prior,D.least,D.first,D.layer,D.next,(D.next.hi.trans D.past).le,
    D.low,D.step,D.motion,fun _ h => D.no_age hreg h,
    fun _ _ _ M L => (D.closed hreg).immediate _ _ _ M (L.trans D.step.lt).le,
    fun _ _ _ _ M g h => (D.closed hreg).stop _ _ _ _ M g (h.trans D.step.lt).le⟩

variable (D : MovingCut hreg q d a p c t δ b r u w)
include D

theorem MovingCut.start : a < u := D.layer.lt.trans_le D.lower

theorem MovingCut.r_le : r ≤ w := by
  rcases D.lower.eq_or_lt with h|h
  · exact le_of_not_gt ((D.stuck.immediate hreg D.next).2 (h.trans_lt D.step.lt))
  exact (le_of_not_gt ((D.stuck.immediate hreg D.next).2 h)).trans D.step.le

theorem MovingCut.no_age (g : j < u) : ¬Age a j u := D.clear _ g

theorem MovingCut.immediate (M : Motion a l j k) (z : j < u) : k < u ∧ k ⋖ l := by
  have G := lt_of_not_ge fun L => D.no_age hreg z (age_part hreg (age_motion M) le_rfl z.le L)
  refine ⟨G,immediate_from_limit hreg M G (D.no_age hreg G) ?_⟩
  intro s h N
  have l := h.lt_of_ne fun e =>
    N.1.ne (D.stuck.quiet_at hreg D.motion (D.low.trans D.band.high) _ _ _ N.2 e 1
      (by decide) (D.stuck.limit.1.trans (D.first.1.trans N.lo)).le)
  exact D.actions.immediate _ _ _ N l

theorem MovingCut.below (M : Motion a l j k) (z : j < u) : l < u := by
  obtain ⟨G,J⟩ := D.immediate hreg M z
  exact (le_of_not_gt (J.2 G)).lt_of_ne fun e =>
    M.1.ne (D.stuck.quiet_at hreg D.motion (D.low.trans D.band.high) _ _ _ M.2 e 1
      (by decide) (D.stuck.limit.1.trans (D.first.1.trans M.lo)).le)

theorem MovingCut.no_over (g : j < u) (L : PrefixLevel a j) : NoOver a j := by
  intro l x y M t k
  have Y := L.blocks (age_motion M) t
  have G := Y.lt_of_ne (by
    intro e
    have T := (D.immediate hreg M (t.trans_lt g)).2
    exact T.lt.not_ge ((show PrefixLevel a y from e.symm ▸ L).blocks
      (motion_roof_age M T) M.1.le))
  exact (D.immediate hreg M (t.trans_lt g)).2.2 G k

theorem MovingCut.closed : ClosedActions a w := by
  have L (x y l) (M : Motion a l x y) (V : l ≤ w) :=
    M.1.trans_le (D.step.le_of_lt (M.hi.trans_le V))
  refine ⟨fun _ _ _ M h => (D.immediate hreg M (L _ _ _ M h)).2,?_⟩
  intro s x y z M g h R
  have k := L _ _ _ M (g.le.trans h)
  rcases lt_or_ge z u with z'|z'
  · exact D.actions.stop _ _ _ _ M g z' R
  have Y := (D.immediate hreg M k).1
  exact D.no_age hreg k (E.comp (age_motion M)
    ((R.lower Y.le z').param (M.lo.trans M.1)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.start
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.r_le
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.no_age
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.no_over
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.closed
