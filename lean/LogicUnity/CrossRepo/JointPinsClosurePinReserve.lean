import LogicUnity.CrossRepo.JointPinsClosurePinStable

/-!
# Finite tests at the common endpoint using a nearby predecessor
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

theorem GuardTest.anchor (T : GuardTest d b k l) (X : b ≤ k) : AnchorTest d b l l := by
  obtain ⟨A,H,Q⟩ := T
  exact ⟨A,H,fun {_ _ _} I P fd fb => Q _ I _ _ P fb (fd.trans X)⟩

theorem GuardLimit.near (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
    (M : AnyMotion (o) d j) (g : p < j)
    (V : IsGreatest {v | Reach j v} l) :
    ∃ b, p < b ∧ b < j ∧ Reach b j ∧ RowGuard d b t δ ∧
      IsGreatest {v | Reach b v} l ∧ AnchorTest d b l l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,v,H,B⟩ := D.shared U
  have E := (H.top.2 (reach_trans H.to_limit V.1)).antisymm (V.2 (D.at_common hreg H))
  subst v
  obtain ⟨b,G,h,R,Y⟩ := D.tail _ (max_lt H.below g)
  have A := (le_max_left _ _).trans G.le
  have u := H.above.trans_le A
  have R' : IsGreatest {v | Reach b v} l :=
    ⟨H.common _ u h R,fun _ Q => H.sub A h.le Q⟩
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  have W := le_of_not_gt (K.2 h)
  have L := H.top.2 H.to_limit
  have T := Y.restrict u.le (show Reach b l from R'.1) (B.trans_lt U.base.bound) B (.inr K)
    (QuietObstruction.safe_succ hreg U ⟨_,pull_reach hreg M.choose_spec R u K⟩ K
      (W.trans D.bound))
  exact ⟨_,(le_max_right _ _).trans_lt G,h,R,Y,R',
    (T.last_test hreg U B (W.trans L) R').anchor K.le⟩

theorem ClusterTests.last (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
    (T : ClusterTests d p j c) (M : AnyMotion (o) d j)
    (V : IsGreatest {v | Reach j v} l) : AnchoredBefore d p l c := by
  obtain ⟨b,g,h,R,_,_,A⟩ := D.near hreg U M T.smaller V
  exact (T.earlier _ g h R).trans A g.le (T.low V.1)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardTest.anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.near
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.last
