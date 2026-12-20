import LogicUnity.CrossRepo.JointPinsClosureClosedCover

/-!
# The first level from the last mover and the control below it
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

structure BeforeCap (q d a p c t δ b r u w v : Ω) : Prop extends
    CappedBand hreg q d a p c t δ b r u w where
  priorClosed : PriorPassages ClosedActions q d t δ
  age : Age a w v
  upper : v ≤ t
  high : ∀ z < v, z ≤ c
  short : c < v → u = c ∧ w = v
  level : PrefixLevel a v

theorem ProperBand.before_cap (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages ClosedActions q d t δ)
    (N : ¬Passable P d t δ) (T : PriorPassages P q d t δ)
    (G : ∀ z, MotionFree a z → P a z) :
    ∃ b r u w v, BeforeCap hreg q d a p c t δ b r u w v := by
  obtain ⟨b,r,u,w,D⟩ := B.capped_band hreg U M J T N G
    (fun _ => B.closed_greatest hreg U K M)
  obtain ⟨v,A,V,H,Q,L⟩ := D.roof hreg
  exact ⟨_,_,_,_,_,D,K,A,V,H,Q,L⟩

theorem MotionFree.closed (D : MotionFree a v) : ClosedActions a v :=
  ⟨fun _ _ _ M h => (D _ _ _ M h).elim,fun _ _ _ _ M l h _ => D _ _ _ M (l.le.trans h)⟩

variable (D : BeforeCap hreg q d a p c t δ b r u w v)
include D

theorem BeforeCap.no_age (g : j < u) (A : Age a j u) : False :=
  D.band.closed_no_age hreg D.stuck D.priorClosed D.first D.layer D.next
    ⟨_,D.motion⟩ D.low g A

theorem BeforeCap.cover (M : Motion a l j k) (z : j < u) :
    ∃ s, AnyMotion (o) d s ∧ Age a s j :=
  (D.band.closed_cover hreg D.stuck D.priorClosed D.first D.layer D.next
    ⟨_,D.motion⟩ D.low M.lo.le z).resolve_left
    (fun V => M.1.not_ge (V.blocks (age_motion M) le_rfl))

theorem BeforeCap.immediate (M : Motion a l j k) (z : j < u) : k < u ∧ k ⋖ l := by
  have G := lt_of_not_ge fun L => D.no_age hreg z (age_part hreg (age_motion M) le_rfl z.le L)
  obtain ⟨s,W,A⟩ := D.cover hreg M z
  exact ⟨G,immediate_from_limit hreg M G (D.no_age hreg G) fun _ h X =>
    D.band.closed_immediate hreg D.stuck D.priorClosed D.first ⟨_,D.motion⟩ D.low W
      (A.le.trans_lt z) A.lo X (.inr A) h⟩

theorem BeforeCap.below (M : Motion a l j k) (z : j < u) : l < u := by
  obtain ⟨G,J⟩ := D.immediate hreg M z
  exact (le_of_not_gt (J.2 G)).lt_of_ne fun e =>
    M.1.ne (D.stuck.quiet_at hreg D.motion (D.low.trans D.band.high) _ _ _ M.2 e 1
      (by decide) (D.stuck.limit.1.trans (D.first.1.trans M.lo)).le)

theorem BeforeCap.no_over (g : j < u) (L : PrefixLevel a j) : NoOver a j := by
  intro l x y M t k
  have Y := L.blocks (age_motion M) t
  have G := Y.lt_of_ne (by
    intro e
    have T := (D.immediate hreg M (t.trans_lt g)).2
    exact T.lt.not_ge ((show PrefixLevel a y from e.symm ▸ L).blocks
      (motion_roof_age M T) M.1.le))
  exact (D.immediate hreg M (t.trans_lt g)).2.2 G k

theorem BeforeCap.closed : ClosedActions a w := by
  have L (x y l) (M : Motion a l x y) (V : l ≤ w) :=
    M.1.trans_le (D.step.le_of_lt (M.hi.trans_le V))
  refine ⟨fun _ _ _ M h => (D.immediate hreg M (L _ _ _ M h)).2,?_⟩
  intro s x y z M g h R
  have k := L _ _ _ M (g.le.trans h)
  obtain ⟨b,W,T⟩ := D.cover hreg M k
  have Z := (le_or_gt z u).resolve_right (by
    intro V
    exact D.no_age hreg k (E.comp (age_motion M)
      ((R.lower (D.immediate hreg M k).1.le V.le).param (M.lo.trans M.1))))
  exact D.band.closed_stop hreg D.stuck D.priorClosed D.first ⟨_,D.motion⟩ D.low
    W (T.le.trans_lt k) T.lo M (.inr T) g Z R

theorem BeforeCap.brief : ShortMotions a v := (D.closed hreg).short.transport D.age

theorem BeforeCap.total (H : NoOver a v) : c = t ∧ Passage d a v t δ :=
  (show CappedEnd hreg q d a p c t δ b r u w v from
    ⟨D.toCappedBand,D.age.le,D.upper,D.high,D.short,D.level,D.brief hreg,H⟩).total hreg

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.before_cap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MotionFree.closed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.no_age
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.cover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.no_over
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.closed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.brief
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.total
