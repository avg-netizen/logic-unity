import LogicUnity.CrossRepo.JointPinsClosureMovingInterval
import LogicUnity.CrossRepo.JointPinsClosureRecurrentReflect

/-!
# The controlled limit inputs have a greatest member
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

def ControlledLimit (q d a p c t δ b r u : Ω) :=
  ¬Step u ∧ ∃ w, MovingCut hreg q d a p c t δ b r u w

theorem initial_control (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (J : LeastObstructionBound δ) (M : Motion (o) p d a)
    (L : LayerEnd a b) (N : Motion (o) r d b) (k : b ≤ c) :
    ControlledLimit hreg q d a p c t δ b r b := by
  have T := U.immediate hreg N
  refine ⟨?_,r,B,U,K.forget,J,M,L,N,le_rfl,k,T,N,?_,
    fun _ _ _ W H => ((L.free T) _ _ _ W (H.trans T.lt).le).elim,
    fun _ _ _ _ W G H _ => L.free T _ _ _ W ((G.trans H).trans T.lt).le⟩
  · rintro ⟨s,w⟩
    obtain ⟨_,g,h⟩ := L.limit hreg w.lt
    exact w.2 g h
  intro z l A
  exact l.not_ge (((L.all _ l).resolve_left A.lo.not_gt).level.blocks A le_rfl)

theorem controlled_sup (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (J : LeastObstructionBound δ) (M : Motion (o) p d a)
    (L : LayerEnd a b) (N : Motion (o) r d b) (s : b ≤ u) (k : u ≤ c)
    (Z : ∀ z < u, ∃ x, z < x ∧ x < u ∧ ControlledLimit hreg q d a p c t δ b r x) :
    ControlledLimit hreg q d a p c t δ b r u := by
  rcases s.eq_or_lt with e|e
  · subst u
    exact initial_control hreg B U K J M L N k
  have n : ¬Step u := by
    rintro ⟨z,j⟩
    obtain ⟨_,g,h,_⟩ := Z _ j.lt
    exact j.2 g h
  have Q : OpenActions a u := by
    constructor
    · intro l x y R g
      obtain ⟨_,w,_,_,_,A⟩ := Z _ g
      exact A.actions.immediate _ _ _ R w
    intro l x y z R g h
    obtain ⟨_,w,_,_,_,A⟩ := Z _ h
    exact A.actions.stop _ _ _ _ R g w
  have r' := (le_of_not_gt ((U.immediate hreg N).2 e)).lt_of_ne
    (fun h => n ⟨_,h ▸ U.immediate hreg N⟩)
  have I : ∀ l j k, Motion a l j k → k < u → k ⋖ l := by
    intro l j k R g
    obtain ⟨_,w,_,_,_,A⟩ := Z _ g
    exact (A.immediate hreg R (R.1.trans w)).2
  have V := B.closed_quiet hreg U K M L N Q.stop I r' k (by
    intro x j
    obtain ⟨_,g,h,_⟩ := Z _ j
    exact ⟨_,g,h⟩)
  have Y := U.limit.flat (k.trans B.high) U.base.bound V
  have d' := N.1.trans e
  obtain ⟨w,W⟩ := Y.motion hreg ((U.limit.reach hreg U.lt.le).2.lower d'.le
    (k.trans B.high)) M.lo le_rfl d' (by
      intro x j
      obtain ⟨_,g,h,_,_,A⟩ := Z _ j
      exact ⟨_,g,h,_,A.motion⟩)
  refine ⟨n,w,B,U,K.forget,J,M,L,N,s,k,U.immediate hreg W,W,?_,Q⟩
  intro z g A
  obtain ⟨_,g,h,_,_,H⟩ := Z _ g
  exact H.clear _ g (age_part hreg A le_rfl g.le h.le)

theorem greatest_control (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (J : LeastObstructionBound δ) (M : Motion (o) p d a)
    (L : LayerEnd a b) (N : Motion (o) r d b) (k : b ≤ c) :
    ∃ u, IsGreatest {z | ControlledLimit hreg q d a p c t δ b r z} u := by
  let T := {z | ControlledLimit hreg q d a p c t δ b r z}
  have C' : c ∈ upperBounds T := by
    rintro z ⟨_,_,H⟩
    exact H.low
  obtain ⟨u,V,G⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds T) ⟨_,C'⟩
  refine ⟨u,?_,V⟩
  by_contra D
  have s := V (show b ∈ T from initial_control hreg B U K J M L N k)
  refine D (controlled_sup hreg B U K J M L N s (le_of_not_gt (G _ C')) ?_)
  intro z g
  have H : ¬∀ w ∈ T, w ≤ z := fun y => G _ (show z ∈ upperBounds T from fun w => y w) g
  push Not at H
  obtain ⟨w,W,h⟩ := H
  exact ⟨w,h,(V W).lt_of_ne (fun e => D (e ▸ W)),W⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.initial_control
#print axioms LogicUnity.CrossRepo.JointPinsClosure.controlled_sup
#print axioms LogicUnity.CrossRepo.JointPinsClosure.greatest_control
