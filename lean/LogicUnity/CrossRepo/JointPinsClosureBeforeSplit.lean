import LogicUnity.CrossRepo.JointPinsClosureBeforeCrossing

/-!
# The two possible passages through the first level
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

section
variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.quiet_end (H : v = t) (wide : w < v)
    (e : E n x y) (l : w < y n) (k : y n < δ)
    (s : i < n) (X : d ≤ x i) (Y : x i < u) : x i = y i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s',S'⟩ := exists_covBy_of_noMaxOrder t
  have W (z) (m : z < y n) : z ≤ v := (S'.le_of_lt
    (m.trans_le (((finite_end_bound hreg D.stuck D.least).2 _ S').le_of_lt k))).trans_eq H.symm
  have Y' := W _ (e.shape.right _ _ s le_rfl)
  have G := wide
  have M := D.mark hreg G e k l s (X.trans (e.shape.le _ s.le)) Y'
  have R := (D.r_le hreg).trans_lt l
  rcases lt_or_ge (x i) b with T|T
  · rcases lt_or_ge (x i) a with z|z
    · exact (D.band.first.hold hreg e ((D.layer.lt.trans D.next.hi).trans R).le k s X z M).1
    exact (D.band.finite_touch hreg D.stuck e k s z (Y.le.trans D.low)
      ((D.layer.all _ T).resolve_left z.not_gt) M).1
  have Z := T.trans (e.shape.le _ s.le)
  have Q := (D.promote hreg G e k R W s (D.layer.lt.le.trans Z) (.inl Z) M).2
  exact (e.shape.le _ s.le).eq_or_lt.resolve_right fun h =>
    (D.below hreg (Q.relative_motion e s (D.layer.lt.trans_le T) h) Y).not_ge
      (D.step.lt.trans l).le

theorem MovingInterval.end_passage (H : v = t) (wide : w < v) : Passage a u w t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  subst v
  obtain ⟨s',S'⟩ := exists_covBy_of_noMaxOrder t
  have P := D.local_restart hreg wide S'
    ((finite_end_bound hreg D.stuck D.least).2 _ S')
  refine ⟨(D.start hreg).le,P,?_,?_⟩
  · intro z g k R
    exact D.no_age hreg k ((R.lower k.le P.lt.le).param g)
  exact fun _ _ _ e l k _ s X => D.quiet_end hreg rfl wide e l k s (D.first.1.le.trans X)

theorem MovingInterval.end_gap (H : v = t) (wide : w < v) (l : d < j) (m : j < u) (R : Reach j t) :
    j = a := by
  rcases lt_trichotomy j a with z|z|z
  · exact ((JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
      _ l z (R.lower z.le D.band.first.bound.le)).elim
  · exact z
  exact ((D.end_passage hreg H wide).gap _ z m R).elim

end

variable (D : BeforeCap hreg q d a p c t δ b r u w v)
include D

theorem BeforeCap.quiet_end (H : v = t)
    (e : E n x y) (l : w < y n) (k : y n < δ)
    (s : i < n) (X : d ≤ x i) (Y : x i < u) : x i = y i :=
  (D.interval hreg).quiet_end hreg H (D.at_end hreg H).1 e l k s X Y

theorem BeforeCap.end_passage (H : v = t) : Passage a u w t δ :=
  (D.interval hreg).end_passage hreg H (D.at_end hreg H).1

theorem BeforeCap.end_gap (H : v = t) (l : d < j) (m : j < u) (R : Reach j t) :
    j = a :=
  (D.interval hreg).end_gap hreg H (D.at_end hreg H).1 l m R

theorem BeforeCap.split : c = t ∧
    (v < t ∧ Passage d a v t δ ∨
      v = t ∧ w < t ∧ Passage a u w t δ ∧
        ∀ z, d < z → z < u → Reach z t → z = a) := by
  refine ⟨D.full hreg,?_⟩
  rcases D.upper.eq_or_lt with h|h
  · exact .inr ⟨h,((D.at_end hreg h).1.trans_eq h),D.end_passage hreg h,
      fun _ => D.end_gap hreg h⟩
  exact .inl ⟨h,(D.early hreg h).2⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.quiet_end
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.end_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.end_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.quiet_end
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.end_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.end_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.split
