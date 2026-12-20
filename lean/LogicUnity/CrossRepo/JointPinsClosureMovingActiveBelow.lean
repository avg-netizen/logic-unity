import LogicUnity.CrossRepo.JointPinsClosureTopFault

/-!
# Cofinal reflection of the interior action to earlier moving intervals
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

def ActionThrough (a u v : Ω) :=
  ∃ s x y, u < x ∧ Motion a s x y ∧ y ⋖ s ∧ s ≤ v

def ActiveInput (q d a p c t δ b r z : Ω) :=
  ¬Step z ∧ ∃ l h, MovingInterval hreg q d a p c t δ b r z l h ∧ ActionThrough a z h

theorem MovingInterval.action_below (A : InteriorAction a u v) (k : j < u) :
    ∃ z, j < z ∧ z < u ∧ ActiveInput hreg q d a p c t δ b r z := by
  classical
  obtain ⟨s,x,y,X,M,Y,V⟩ := A
  have g := (le_of_not_gt (D.step.2 X)).trans_lt (M.1.trans (M.hi.trans V))
  have B := D.lower.lt_of_ne fun h => D.no_final_layer hreg g (h ▸ D.layer)
  let F : Finset Ω := {a,u,x,y,s}
  have A' : a ∈ F := by simp [F]
  have U : u ∈ F := by simp [F]
  have X' : x ∈ F := by simp [F]
  have S' : s ∈ F := by simp [F]
  have h := X.trans (M.1.trans M.hi)
  obtain ⟨f,P,z,l,N,_,_,_,L,_⟩ := D.cofinal_copy hreg g (max_lt k B) (F:=F) (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans V)),h.trans V,M.1.trans (M.hi.trans V),
      M.hi.trans V,V])
  obtain ⟨J,b'⟩ := max_lt_iff.mp z
  obtain ⟨v',D',_,_⟩ := D.earlier_interval hreg N b'.le l
  have G := P.fix _ A' (D.start hreg)
  have Q := M.map P A' X' (by simp [F]) S'
  rw [G] at Q
  have R : Reach (f u) (f s) := P.keep _ _ _
    (Reach.lower (D.top hreg g).1 h.le V.le) (fun _ _ => ⟨U,S'⟩)
  have p := D'.level.blocks (R.param (D'.start hreg)) (D'.step.le.trans D'.age.le)
  exact ⟨_,J,l,L,_,_,D',_,_,_,P.mono _ U _ X' X,Q,
    D.actions.immediate _ _ _ Q (P.bound _ S'),p⟩

theorem MovingInterval.active_cofinal (N : EndpointFault a v) :
    ∀ z < u, ∃ x, z < x ∧ x < u ∧ ActiveInput hreg q d a p c t δ b r x :=
  fun _ h => D.action_below hreg (D.fault_action hreg N) h

theorem MovingInterval.terminal_only (H : ∀ z < u, ¬ActiveInput hreg q d a p c t δ b r z)
    (A : ActionThrough a u v) : ∃ x y, u < x ∧ Motion a v x y ∧ y ⋖ v := by
  obtain ⟨s,x,y,X,M,Y,V⟩ := A
  rcases V.eq_or_lt with e|e
  · exact ⟨_,_,X,e ▸ M,e ▸ Y⟩
  obtain ⟨_,_,p,W⟩ := D.action_below hreg ⟨s,x,y,X,M,Y,e⟩ (D.start hreg)
  exact (H _ p W).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.action_below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.active_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.terminal_only
