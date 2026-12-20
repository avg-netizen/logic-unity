import LogicUnity.CrossRepo.JointPinsClosureRecurrentFailure

/-!
# Reflection below the input at a nontrivial interval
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

theorem MovingInterval.cofinal_copy (g : w < v) (h : j < u)
    (low : ∀ z ∈ F, z < v) :
    ∃ f, PosCopy u u F f ∧ j < f u ∧ f u < u ∧
      Motion (o) (f w) d (f u) ∧ f u ⋖ f w ∧ f w < u ∧
      Reach (f u) (f w) ∧ ¬Step (f u) ∧ Age a (f u) (f w) := by
  classical
  have T : Reach u v := (D.top hreg g).1
  have k := D.step.lt
  have R := T.lower k.le g.le
  let G := insert (o) (insert d (insert a (insert u (insert w (insert j F)))))
  have O : o ∈ G := by simp [G]
  have X : d ∈ G := by simp [G]
  have Y : a ∈ G := by simp [G]
  have B : u ∈ G := by simp [G]
  have W : w ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have z := k.trans g
  have y := D.motion.1
  obtain ⟨f,Q⟩ := E.respond T G (by
    intro x m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|m
    exacts [D.first.lo.trans (y.trans z),y.trans z,(D.start hreg).trans z,
      z,g,h.trans z,low _ m])
  have P : PosCopy u u G f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have M := D.motion.map P O X B W
  rw [P.fix _ O (D.first.lo.trans y),P.fix _ X y] at M
  have E := D.stuck.immediate hreg M
  have V : Reach (f u) (f w) := P.keep _ _ _ R (fun _ _ => ⟨B,W⟩)
  have l := (P.fix _ Y (D.start hreg)).symm.trans_lt (P.mono _ Y _ B (D.start hreg))
  exact ⟨f,P.restrict I,(P.fix _ J h).symm.trans_lt (P.mono _ J _ B h),P.bound _ B,M,
    E,P.bound _ W,V,no_step_of_reach V E.lt,V.param l⟩

theorem MovingInterval.no_final_layer (g : w < v) (Z : LayerEnd j u) : False := by
  obtain ⟨f,_,h,l,_,E,_,V,_⟩ := D.cofinal_copy hreg g Z.lt (F:=∅) (by simp)
  exact ((Z.all _ l).resolve_left h.not_gt).no_reach h E.lt V

theorem MovingInterval.fault_long (N : EndpointFault a v) : w < v := by
  refine D.age.le.lt_of_ne ?_
  intro e
  have H : ClosedActions a v := e ▸ D.closed hreg
  rcases N with ⟨x,y,M,Z⟩|⟨x,y,s,M,_,k,R⟩
  exacts [Z (H.immediate _ _ _ M le_rfl),H.stop _ _ _ _ M k.lt le_rfl R]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.cofinal_copy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.no_final_layer
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.fault_long
