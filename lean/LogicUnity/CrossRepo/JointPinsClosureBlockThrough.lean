import LogicUnity.CrossRepo.JointPinsClosureReachSpan
import LogicUnity.CrossRepo.JointPinsClosureWindowLift

/-!
# Finite support tests up to a shared cutoff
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

theorem BlockThrough.enlarge (H : BlockThrough d u j k) (g : k ≤ l) :
    BlockThrough d u j l := by
  obtain ⟨A,B,T⟩ := H
  exact ⟨A,fun _ m => (B _ m).trans g,T⟩

theorem BlockThrough.next (H : BlockThrough d u j l) (K : j ⋖ k) (g : k ≤ l) :
    BlockThrough d u k l := by
  classical
  obtain ⟨A,B,T⟩ := H
  refine ⟨insert j (insert k A),?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [K.le.trans g,g,B _ m]
  intro F I b f P X Y
  have R := T _ (fun _ m => I (by simp [m])) _ _ P X Y
  exact le_of_not_gt (K.2 (R.trans_lt
    (P.mono _ (I (by simp)) _ (I (by simp)) K.lt)))

theorem BlockThrough.finite (H : BlockThrough d u j l) (G : FiniteLayer j k) (g : k ≤ l) :
    BlockThrough d u k l := by
  obtain ⟨n,T⟩ := G
  induction n generalizing k with
  | zero => exact iterSucc_zero.mp T ▸ H
  | succ n ih =>
    obtain ⟨_,R,Q⟩ := T
    exact (ih (Q.le.trans g) R).next Q g

theorem BlockThrough.level (H : BlockThrough d u j j) (g : d < u) (h : u ≤ j) :
    PrefixLevel u j := by
  classical
  obtain ⟨A,L,T⟩ := H
  let B := {d,u} ∪ A
  refine ⟨B,?_,?_⟩
  · intro z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [g.le.trans h,h,L _ m]
  intro F I b _ f P X
  have Q : PosCopy b d F f :=
    ⟨P.mono,fun _ m h => X _ m (h.trans g).le,P.bound,P.keep⟩
  exact T _ (fun _ m => I (by simp [B,m])) _ _ Q
    (X _ (I (by simp [B])) g.le) (X _ (I (by simp [B])) le_rfl).ge

theorem BlockThrough.below (H : BlockThrough d u j k) (g : k < l) :
    BlockBelow d u j l := by
  obtain ⟨A,B,T⟩ := H
  exact ⟨A,fun _ m => (B _ m).trans_lt g,T⟩

theorem BlockBelow.through (H : BlockBelow d u j k) : BlockThrough d u j k := by
  obtain ⟨A,B,T⟩ := H
  exact ⟨A,fun _ m => (B _ m).le,T⟩

theorem BlockThrough.reach (H : BlockThrough d u j k)
    (g : j < k) (V : Reach k l) (T : Span n k l)
    (N : ∀ z, j < z → z < k → ¬ReachSpan n z) : BlockThrough d u k l := by
  classical
  obtain ⟨A,B,M⟩ := H
  obtain ⟨X,Y,P⟩ := T.support
  let I := {j,k,l} ∪ (A ∪ X)
  refine ⟨I,?_,?_⟩
  · intro z m
    simp only [I,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m
    exacts [g.le.trans T.le,T.le,le_rfl,(B _ m).trans T.le,Y _ m]
  intro F W a f Q D U
  have J : j ∈ F := W (by simp [I])
  have K : k ∈ F := W (by simp [I])
  have L : l ∈ F := W (by simp [I])
  have R : Reach (f k) (f l) := Q.keep _ _ _ V (fun _ _ => ⟨K,L⟩)
  have p := (M _ (fun _ m => W (by simp [I,m])) _ _ Q D U).trans_lt
    (Q.mono _ J _ K g)
  exact le_of_not_gt fun h => N _ p h ⟨_,R,P _ (fun _ m => W (by simp [I,m])) _ Q.mono⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockThrough.enlarge
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockThrough.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockThrough.finite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockThrough.level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockThrough.below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockBelow.through
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockThrough.reach
