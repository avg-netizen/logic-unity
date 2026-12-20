import LogicUnity.CrossRepo.JointPinsClosureAfterTower
import LogicUnity.CrossRepo.JointPinsClosureHighPair

/-!
# Two local tests independent of the numerical bound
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

variable {s' z' : Ω} {f' : ℕ → Ω}

structure ClosedActions (a v : Ω) : Prop where
  immediate : ∀ s x y, Motion a s x y → s ≤ v → y ⋖ s
  stop : ∀ s x y z, Motion a s x y → s < z → z ≤ v → Reach y z → False

theorem ClosedActions.short (D : ClosedActions a v) : ShortMotions a v :=
  fun _ _ _ _ M g h => D.stop _ _ _ _ M g h.le

include hreg in
theorem AfterBound.reach_end (D : AfterBound n a v)
    (M : Motion a s' j k) (l : s' < z') (h : z' ≤ v) (R : Reach k z') : False := by
  classical
  let F : Finset Ω := {a,j,k,s'}
  obtain ⟨f,H⟩ := R.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans l)),M.1.trans (M.hi.trans l),
      M.hi.trans l,l])
  have Q : PosCopy k k F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : j ∈ F := by simp [F]
  have Z : s' ∈ F := by simp [F]
  have G := M.map Q X Y (by simp [F]) Z
  rw [Q.fix _ X (M.lo.trans M.1),Q.fix _ Y M.1] at G
  have A : Age a j z' := E.comp (age_motion M) (R.param (M.lo.trans M.1))
  have L := Q.bound _ Z
  obtain ⟨_,W,V⟩ := span_limit L (reach_dense R (M.hi.trans l)) n
  exact D _ _ _ _ G (W.end_le V.le) ((M.hi.trans l).trans_le h)
    (age_part hreg A (G.1.trans G.hi).le L.le (M.hi.trans l).le)

include hreg in
theorem SomeBound.closed (H : SomeBound a v) : ClosedActions a v := by
  obtain ⟨n,D⟩ := H
  exact ⟨fun _ _ _ M l => D.immediate hreg M (M.hi.trans_le l),
    fun _ _ _ _ M => D.reach_end hreg M⟩

include hreg in
theorem AfterTower.closed (T : AfterTower q d t δ f') :
    PriorPassages ClosedActions q d t δ := by
  intro z l h R
  obtain ⟨a,v,w,J,P,Y⟩ := T.prior _ l h R
  exact ⟨_,_,_,J,P.imp_right (fun Q => Q.closed hreg),Y⟩

theorem ShortMotions.transport (T : ShortMotions a w) (A : Age a w v) :
    ShortMotions a v := by
  classical
  intro s x y z M g h R
  let F : Finset Ω := {a,x,y,s,z}
  have U := g.trans h
  obtain ⟨f,H⟩ := A.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans U)),M.1.trans (M.hi.trans U),M.hi.trans U,U,h])
  have Q : PosCopy w a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : y ∈ F := by simp [F]
  have S' : s ∈ F := by simp [F]
  have Z : z ∈ F := by simp [F]
  have G := M.map Q X (by simp [F]) Y S'
  have E : f a = a := H.pin 0 (by decide) X
  rw [E] at G
  exact T _ _ _ _ G (Q.mono _ S' _ Z g) (Q.bound _ Z)
    (Q.keep _ _ _ R (fun _ _ => ⟨Y,Z⟩))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClosedActions.short
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterBound.reach_end
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SomeBound.closed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterTower.closed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortMotions.transport
