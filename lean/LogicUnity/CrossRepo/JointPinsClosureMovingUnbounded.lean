import LogicUnity.CrossRepo.JointPinsClosureMovingLimit

/-!
# An unbounded finite tail forces the next limit input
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
variable {s' z' y' : Ω}

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.force_limit
    (F' : ¬∃ z, NearLayer v z ∧ ∀ x, AnyMotion (o) d x → x ≤ c → x ≤ z) :
    ∃ j, LayerEnd v j ∧ j ≤ c ∧ AnyMotion (o) d j := by
  have G : ¬NearLayer v c := fun h => F' ⟨c,h,fun _ _ x => x⟩
  obtain ⟨j,k,L⟩ := layer_end G
  refine ⟨j,L,k,?_⟩
  by_cases X : ∃ z, AnyMotion (o) d z ∧ j ≤ z ∧ z ≤ c
  · obtain ⟨_,R,m,l⟩ := X
    exact D.next_limit_motion hreg L R m l
  have Y := D.liftable hreg L k
  refine Y.flat.motion hreg (Reach.lower D.band.top.1 Y.lt.le k) D.first.lo D.first.1.le Y.lt ?_
  intro x h
  have W : ¬∀ r, AnyMotion (o) d r → r ≤ c → r ≤ x := fun Q => F' ⟨x,L.all _ h,Q⟩
  push Not at W
  obtain ⟨y,M,Z,m⟩ := W
  exact ⟨_,m,lt_of_not_ge fun g => X ⟨_,M,g,Z⟩,M⟩

theorem MovingInterval.limit_advance (K : PriorPassages RecurrentActions q d t δ)
    (L : LayerEnd v j) (M : AnyMotion (o) d k) (g : j < k) (h : k ≤ c) :
    ControlledLimit hreg q d a p c t δ b r j := by
  obtain ⟨s,N⟩ := D.next_limit_motion hreg L M g.le h
  have G := (D.step.lt.trans_le D.age.le).trans L.lt
  have J : ¬Step j := by
    rintro ⟨z,s⟩
    obtain ⟨_,l,h⟩ := L.limit hreg s.lt
    exact s.2 l h
  exact ⟨J,s,D.band,D.stuck,D.prior,D.least,D.first,D.layer,D.next,
    D.lower.trans G.le,g.le.trans h,D.stuck.immediate hreg N,N,
    fun _ z => D.clear_next hreg L z,
    D.band.open_before hreg D.stuck K D.first ⟨_,N⟩ ((D.start hreg).trans G) J M g h⟩

theorem MovingInterval.final_limit (K : PriorPassages RecurrentActions q d t δ)
    (C' : v ≤ c) (H : v < t) (maximal : ∀ z, ControlledLimit hreg q d a p c t δ b r z → z ≤ u)
    (N : ¬Passable RecurrentActions d t δ) :
    ∃ j, LayerEnd v j ∧ j ≤ c ∧ AnyMotion (o) d j ∧
      (∀ z, AnyMotion (o) d z → z ≤ c → z ≤ j) ∧ ¬OpenActions a j := by
  obtain ⟨j,L,h,⟨s,Q⟩⟩ := D.force_limit hreg (fun F => N (D.finite_pass hreg C' H F).2)
  have G := (D.step.lt.trans_le D.age.le).trans L.lt
  refine ⟨_,L,h,⟨_,Q⟩,fun _ M k => le_of_not_gt fun l =>
    G.not_ge (maximal _ (D.limit_advance hreg K L M l k)),?_⟩
  intro P
  refine G.not_ge (maximal j ⟨?_,s,D.band,D.stuck,D.prior,D.least,D.first,D.layer,D.next,
    D.lower.trans G.le,h,D.stuck.immediate hreg Q,Q,fun _ z => D.clear_next hreg L z,P⟩)
  rintro ⟨z,s⟩
  obtain ⟨_,l,h⟩ := L.limit hreg s.lt
  exact s.2 l h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.force_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.limit_advance
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.final_limit
