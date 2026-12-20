import LogicUnity.CrossRepo.JointPinsClosureMovingActivity

/-!
# A crossing at the original top also forces failure at the level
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

omit D in
theorem HighPair.lower (H : HighPair a v l j k) : Motion a v j k := by
  classical
  refine ⟨H.motion.1,unfold_E.mpr ⟨trip_shape H.motion.lo H.motion.1.le H.low,?_⟩⟩
  intro F s
  let G := insert v F
  have I : F ⊆ G := Finset.subset_insert _ _
  have V : v ∈ G := Finset.mem_insert_self _ _
  obtain ⟨f,P,X,Y,T⟩ := high_response H.motion H.test H.age H.low H.step.lt (F:=G) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [H.step.lt,(s _ m).trans H.step.lt])
  have Q := P.restrict I
  refine ⟨f,Q.mono,Q.fix,?_,fun z m => (P.mono _ (I m) _ V (s _ m)).trans_eq T,Q.keep⟩
  intro i k m
  interval_cases i
  exacts [X,Y,(lt_irrefl v (s _ m)).elim]

omit D in
theorem HighPair.fault (H : HighPair a v l j k) :
    ∃ x, Motion a v x j ∧ ¬j ⋖ v := by
  classical
  let F : Finset Ω := {a,j,k,v}
  obtain ⟨f,P,X,Y,T⟩ := high_response H.motion H.test H.age H.low H.step.lt (F:=F) (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [H.motion.lo.trans H.motion.1 |>.trans H.motion.hi,
      H.motion.1.trans H.motion.hi,H.motion.hi,H.step.lt])
  have M := H.lower.map P (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  rw [X,Y,T] at M
  exact ⟨_,M,fun E => E.2 H.motion.1 H.low⟩

theorem MovingInterval.top_fault (H : v = t) (g : w < v) : EndpointFault a v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,L⟩ := exists_covBy_of_noMaxOrder v
  obtain ⟨x,y,X,M⟩ := D.high_pair hreg H g L
  obtain ⟨z,P,Q⟩ := M.fault
  exact .inl ⟨_,_,P,Q⟩

theorem MovingInterval.common_fault
    (R : (v < t ∧ LimitPassage hreg a d v t δ) ∨ (v = t ∧ TopPassage d a u w t δ)) :
    EndpointFault a v := by
  rcases R with ⟨_,_,_,_,_,_,_,_,_,N⟩|⟨H,P,_⟩
  · exact N
  exact D.top_fault hreg H (P.restart.upper.trans_eq H.symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.HighPair.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.HighPair.fault
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.top_fault
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.common_fault
