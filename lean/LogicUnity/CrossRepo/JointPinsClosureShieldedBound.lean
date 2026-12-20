import LogicUnity.CrossRepo.JointPinsClosureShieldedGreatest

/-!
# Moving inputs stay in the finite tail of the last shielded interval below the top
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
variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.unbounded (g : v < t)
    (F' : ¬∃ z, NearLayer v z ∧ ∀ x, AnyMotion (o) d x → x ≤ c → x ≤ z) :
    ∃ j, u < j ∧ HasShields hreg q d a p c t δ b r j := by
  have B := D.band
  have G : ¬NearLayer v c := fun h => F' ⟨c,h,fun _ _ x => x⟩
  obtain ⟨j,k,L⟩ := layer_end G
  have t' := k.trans B.high
  have S' := L.shields hreg D.stuck t' ((D.start hreg).trans (D.up hreg)).le (by
    intro z l h
    exact D.tail_shield hreg g ((L.all _ h).resolve_left l.not_gt) (D.cover hreg l)
      (h.le.trans t') (fun _ s => (s.trans h).le.trans k))
  have p := ((D.r_le hreg).trans D.age.le).trans_lt L.lt
  have y := (D.up hreg).trans L.lt
  refine ⟨j,y,?_⟩
  by_cases X : ∃ z, AnyMotion (o) d z ∧ j ≤ z ∧ z ≤ c
  · obtain ⟨_,⟨_,R⟩,m,l⟩ := X
    have V := B.shielded_lift hreg D.stuck D.unique D.first D.next D.layer p k
      (fun _ => L.limit hreg) S'
    have T := V.terminal (Reach.lower B.top.1 (V.lt.le.trans m) l) m
    obtain ⟨w,M⟩ := T.pull_motion hreg m R (D.first.1.trans V.lt)
    exact ⟨w,B,D.stuck,D.unique,D.least,D.first,D.layer,D.next,D.lower.trans y.le,
      k,D.stuck.immediate hreg M,M,L.not_step hreg,S'⟩
  refine B.shielded_sup hreg D.stuck D.unique D.least D.first D.layer D.next p k ?_ S'
  intro x h
  have W : ¬∀ r, AnyMotion (o) d r → r ≤ c → r ≤ x := fun Q => F' ⟨x,L.all _ h,Q⟩
  push Not at W
  obtain ⟨y,M,Z,m⟩ := W
  exact ⟨_,m,lt_of_not_ge fun g => X ⟨_,M,g,Z⟩,M⟩

theorem ShieldedExit.bounded (g : v < t)
    (maximal : ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u) :
    ∃ z, NearLayer v z ∧ ∀ x, AnyMotion (o) d x → x ≤ c → x ≤ z := by
  by_contra H
  obtain ⟨_,p,N⟩ := D.unbounded hreg g H
  exact p.not_ge (maximal _ N)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.unbounded
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.bounded
