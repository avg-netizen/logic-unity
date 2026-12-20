import LogicUnity.CrossRepo.JointPinsClosureWindowChain
import LogicUnity.CrossRepo.JointPinsClosureShieldedFinal

/-!
# A restart through any number of isolated moving inputs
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
variable {u' w' : Ω}
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.finite_exit (N : Motion (o) w' d u') (V : u' ≤ v)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ u')
    (Z : ∀ j ≤ u', ¬MotionAccum hreg d u j) :
    ShieldedExit hreg q d a p c t δ b r u w v u' w' := by
  have G := J _ ⟨_,D.motion⟩ (D.up hreg).le
  rcases G.eq_or_lt with g|g
  · subst u'
    have E := le_antisymm (le_of_not_gt (D.step.2 N.hi))
      (le_of_not_gt ((D.stuck.immediate hreg N).2 D.motion.hi))
    subst w'
    exact D.same_exit hreg J
  have L := D.stuck.immediate hreg N
  have H {j} (h : u ≤ j) (l : j ≤ u') := D.isolated_chain hreg N V Z h l
  have k := V.trans D.inside
  have Q := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique N (D.start hreg) g k
      ((D.reach hreg).lower g.le V))
    (D.start hreg) g.le k N.hi.le
  refine D.immediate_exit g.le N V (fun M => J _ M)
    ((H g.le le_rfl).1.gate D.motion.1 G L) (fun h k => (H h k).1) ?_ ?_
  · intro j _
    obtain ⟨A,B,T⟩ := Q
    exact ⟨A,B,fun _ I _ _ P m => T _ I _ _ P (m.trans (min_le_right _ _))⟩
  intro l F f P O X A U W m p
  obtain ⟨s,T⟩ := D.skips hreg P O X A U W m p
  exact le_of_not_gt fun h => T ((H s.le (L.le_of_lt h)).2.1 s)

theorem ShieldedWindow.exit_or_accum :
    (∃ u' w', ShieldedExit hreg q d a p c t δ b r u w v u' w') ∨
      ∃ j, j ≤ v ∧ MotionAccum hreg d u j ∧ ∀ z < j, ¬MotionAccum hreg d u z := by
  by_cases M : ∃ j, j ≤ v ∧ MotionAccum hreg d u j
  · obtain ⟨j,⟨h,T⟩,N⟩ := (@wellFounded_lt Ω _ _).has_min
      {z | z ≤ v ∧ MotionAccum hreg d u z} M
    exact .inr ⟨_,h,T,fun _ l Z => N _ ⟨l.le.trans h,Z⟩ l⟩
  let T := {j | j ≤ v ∧ AnyMotion (o) d j}
  have H : v ∈ upperBounds T := fun _ h => h.1
  obtain ⟨j,J,N⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds T) ⟨_,H⟩
  have k := le_of_not_gt (N _ H)
  have G : u ∈ T := ⟨(D.up hreg).le,_,D.motion⟩
  have K : j ∈ T := by
    by_contra A
    refine M ⟨_,k,(J G).lt_of_ne (fun e => A (e ▸ G)),?_⟩
    intro z g
    have L : ¬∀ y ∈ T, y ≤ z := fun V => N z (show z ∈ upperBounds T from
      fun y m => V y m) g
    push Not at L
    obtain ⟨y,V,m⟩ := L
    exact ⟨_,m,(J V).lt_of_ne fun e => A (e ▸ V),V.2⟩
  obtain ⟨w',Q⟩ := K.2
  exact .inl ⟨_,_,D.finite_exit hreg Q k (fun _ V m => J ⟨m,V⟩)
    (fun _ h T => M ⟨_,h.trans k,T⟩)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.finite_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.exit_or_accum
