import LogicUnity.CrossRepo.JointPinsClosureRootRestart

/-!
# Cutting a marked motion at the successor of a greatest reach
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

theorem cut_motion (M : Motion a s' z' y') (B : l ⋖ k) (G : l < s')
    (h : j ≤ z') (V : y' ≤ l) (R : IsGreatest {z | Reach j z} l)
    (T : Marked (Response 2 (triple a z' s') (triple a y' s') E E) s' j j) :
    Motion a k z' y' := by
  classical
  obtain ⟨A,L,W⟩ := T
  refine ⟨M.1,unfold_E.mpr ⟨trip_shape M.lo M.1.le (V.trans_lt B.lt),?_⟩⟩
  intro F low
  let Q := {j,l,y'} ∪ (A ∪ F)
  have J : j ∈ Q := by simp [Q]
  have K : l ∈ Q := by simp [Q]
  have Y : y' ∈ Q := by simp [Q]
  have U : F ⊆ Q := fun _ m => by simp [Q,m]
  obtain ⟨f,P⟩ := M.2.respond Q (by
    intro z m
    simp only [Q,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m
    exacts [h.trans_lt (M.1.trans M.hi),G,M.hi,L _ m,(B.le_of_lt (low _ m)).trans_lt G])
  have N := W _ _ P (fun _ m => by simp [Q,m])
  have D := (P.mono _ J _ Y (h.trans_lt M.1)).trans_eq
    (show f y' = z' from P.pin 1 (by decide) Y)
  have H := (show Reach j l from R.1).lower N (D.le.trans (M.1.le.trans V))
  have X := R.2 (reach_trans H (show Reach (f j) (f l) from P.keep _ _ _ R.1
    (fun _ _ => ⟨J,K⟩)))
  refine ⟨f,fun _ m _ r => P.mono _ (U m) _ (U r),fun _ m => P.fix _ (U m),
    ?_,?_,fun _ _ _ E m => P.keep _ _ _ E (fun _ i => ⟨U (m _ i).1,U (m _ i).2⟩)⟩
  · intro i r m
    interval_cases i
    · exact P.pin 0 (by decide) (U m)
    · exact P.pin 1 (by decide) (U m)
    exact (lt_irrefl k (low _ m)).elim
  intro z m
  exact ((B.le_of_lt (low _ m)).eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun g => (P.mono _ (U m) _ K g).le)).trans_lt (X.trans_lt B.lt)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.cut_motion
