import LogicUnity.CrossRepo.JointPinsClosureRootRestart

/-!
# A finite test for the last point even with cofinal families inside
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

variable (D : RootControl j k l)
include D

include hreg in
theorem RootControl.last_test (nz : o < j) (h : k ≤ l)
    (R : IsGreatest {z | Reach j z} l) : RelativeBlock j l l := by
  classical
  obtain ⟨A,B,T⟩ := max_level hreg nz R
  let G := {j,k,l} ∪ A
  have J : j ∈ G := by simp [G]
  have K : k ∈ G := by simp [G]
  have V : l ∈ G := by simp [G]
  have Y (z) (m : z ∈ G) : z ≤ l := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [D.finite.le.trans h,h,le_rfl,B _ m]
  refine ⟨G,Y,?_⟩
  intro F I s a f P X
  have Q := P.restrict I
  have M := D.raise Q.mono J K X
  by_contra! L
  have N (z) (m : z ∈ G) : f z < l := (Y _ m).eq_or_lt.elim
    (fun e => (congrArg f e).trans_lt L) (fun g => (Q.mono _ m _ V g).trans L)
  have W : PosCopy s k G (restoreThrough k f) := by
    refine ⟨restore_order Q.mono K M,fun _ _ g => if_pos g.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z k with g|g
      · exact (show restoreThrough k f z = z from if_pos g).trans_lt
          (g.trans_lt (M.trans_lt (Q.bound _ K)))
      exact (show restoreThrough k f z = f z from if_neg g.not_ge).trans_lt (Q.bound _ m)
    intro n x y e m
    have b := (m _ le_rfl).2
    exact D.keep e m Q J K X (Y _ b) (N _ b).le (N _ b)
      (fun {_ _ _ _} e' h w => D.fix e' h w.le)
  have Z := T _ (fun _ m => by simp [G,m]) _ _ _ W
    (fun _ _ g => if_pos (g.trans D.finite.le))
  rcases h.eq_or_lt with rfl|h
  · exact L.not_ge M
  exact L.not_ge (Z.trans_eq (show restoreThrough k f l = f l from if_neg h.not_ge))

omit D in
theorem ControlledBase.end_test (A : ControlledBase hreg q d a p c t δ b r u w v j)
    (U : EarlierLifts hreg d u j) (g : j < l) (R : IsGreatest {z | Reach j z} l) :
    BlockThrough d u l l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  have B := A.control hreg H R.1
  exact (B.last_test hreg (A.first.lo.trans (A.motion.1.trans A.roof.lt))
    (le_of_not_gt (H.2 g)) R).after (A.block hreg U g R)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.last_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.end_test
