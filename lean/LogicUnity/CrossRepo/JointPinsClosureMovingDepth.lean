import LogicUnity.CrossRepo.JointPinsClosureMovingAnchor

/-!
# Transferring a failed bound to cofinally many earlier moving intervals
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

theorem MovingInterval.copy_into_interval (h : j < u) (H : w < k) (K : k < v)
    (L : ∀ z ∈ F, z ≤ k) :
    ∃ f v', PosCopy u u F f ∧ j < f u ∧ f u < u ∧ ¬Step (f u) ∧
      MovingInterval hreg q d a p c t δ b r (f u) (f w) v' ∧ v' < u ∧
      Reach (f u) (f k) ∧ f k ≤ v' := by
  classical
  have g := H.trans K
  have B := D.lower.lt_of_ne fun e => D.no_final_layer hreg g (e ▸ D.layer)
  let G := insert u (insert k F)
  have I : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,P,z,l,N,_,_,_,Q,_⟩ := D.cofinal_copy hreg g (max_lt h B) (F:=G) (by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [D.step.lt.trans g,K,(L _ m).trans_lt K])
  obtain ⟨J,b'⟩ := max_lt_iff.mp z
  obtain ⟨v',D',Z,_⟩ := D.earlier_interval hreg N b'.le l
  have R : Reach (f u) (f k) := P.keep _ _ _
    (Reach.lower (D.top hreg g).1 (D.step.lt.trans H).le K.le) (fun _ _ => by simp [G])
  exact ⟨f,v',P.restrict I,J,l,Q,D',Z,R,
    D'.level.blocks (R.param (D'.start hreg)) (D'.step.le.trans D'.age.le)⟩

theorem MovingInterval.drop_bound (N : ¬AfterBound (n+1) u v) (h : j < u) :
    ∃ z l s, j < z ∧ z < u ∧ ¬Step z ∧
      MovingInterval hreg q d a p c t δ b r z l s ∧ s < u ∧ ¬AfterBound n z s := by
  classical
  unfold AfterBound at N
  push Not at N
  obtain ⟨t',x,y,k,M,⟨p',X,Y⟩,K,A,_⟩ := N
  obtain ⟨W,L,T⟩ := X.support
  let F : Finset Ω := {u,t',x,y,p',k} ∪ W
  have J := (le_of_not_gt (D.step.2 M.lo)).trans_lt (M.1.trans (M.hi.trans_le A.le))
  obtain ⟨f,s,P,z,l,Q,D',V,_,H⟩ := D.copy_into_interval hreg h J K (F:=F) (by
    intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [(D.step.lt.trans J).le,A.le,
      (M.1.trans M.hi).le.trans A.le,M.hi.le.trans A.le,Y.le,le_rfl,(L _ m).trans Y.le])
  have U : u ∈ F := by simp [F]
  have I : t' ∈ F := by simp [F]
  have B : p' ∈ F := by simp [F]
  have G := M.map P U (by simp [F]) (by simp [F]) I
  have E := (age_part hreg A le_rfl X.le Y.le).map P U I B
  have m := T _ (fun _ i => by simp [F,i]) _ P.mono
  exact ⟨_,_,_,z,l,Q,D',V,fun Z => Z _ _ _ _ G m
    ((P.mono _ B _ (by simp [F]) Y).trans_le H) E⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.copy_into_interval
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.drop_bound
