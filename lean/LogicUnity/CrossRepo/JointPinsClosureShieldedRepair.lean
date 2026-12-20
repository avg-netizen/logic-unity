import LogicUnity.CrossRepo.JointPinsClosureShieldedTerminal

/-!
# Repairing a displaced copy and bounding the image of the endpoint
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

theorem ShieldedExit.repair (H : PosCopy l d F f) (X : d ∈ F)
    (W : w' ∈ F) (m : w' ≤ f d)
    (src : ∀ z ∈ F, z ≤ v) (dst : ∀ z ∈ F, f z ≤ v) :
    PosCopy l w' F (restoreThrough w' f) :=
  repair_prefix hreg D.stuck (D.motion.1.trans (D.cut hreg)) (D.upper hreg)
    (fun e => D.terminal hreg e)
    (fun e V h T j => D.touch hreg e V h (fun _ l => l.le.trans T) j)
    H X W m src dst

theorem ShieldedExit.protect :
    ∃ B : Finset Ω, (∀ z ∈ B, z ≤ v) ∧ ∀ F, B ⊆ F →
      ∀ l f, PosCopy l d F f → w' ≤ f d → v ≤ f v := by
  classical
  have p' := D.motion.1.trans (D.up hreg)
  rcases le_or_gt v w' with z|cut_lt
  · refine ⟨{d,v},?_,?_⟩
    · intro y m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl
      exacts [p'.le,le_rfl]
    intro F I l f H m
    exact z.trans (m.trans (H.mono _ (I (by simp)) _ (I (by simp)) p').le)
  obtain ⟨A,L,J⟩ := D.level
  let B := {d,w',v} ∪ A
  have G := D.start hreg
  have S' (x) (m : x ∈ B) : x ≤ v := by
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [p'.le,cut_lt.le,le_rfl,L _ m]
  refine ⟨B,S',?_⟩
  intro F I l f H m
  by_contra! t'
  have P := H.restrict I
  have X : d ∈ B := by simp [B]
  have V : v ∈ B := by simp [B]
  have E (x) (j : x ∈ B) : f x ≤ v := (S' _ j).eq_or_lt.elim
    (fun e => ((congrArg f e).trans_lt t').le)
    (fun e => ((P.mono _ j _ V e).trans t').le)
  have T := D.repair hreg P X (by simp [B]) m S' E
  have H' := J _ (fun _ m => by simp [B,m]) _ _ _ T
      (fun _ _ h => if_pos (h.trans (G.trans (D.cut hreg)).le))
  exact H'.not_gt ((show restoreThrough w' f v = f v from if_neg cut_lt.not_ge).trans_lt t')

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.repair
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.protect
