import LogicUnity.CrossRepo.JointPinsClosureMovingUnbounded

/-!
# Restoring the prefix test and stopping crossings at the next limit’s successor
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
theorem PrefixLevel.raise_test (H : PrefixLevel a v) (G : RaisedTest v l l) (h : v ≤ l) :
    PrefixLevel a l := by
  classical
  obtain ⟨A,X,L⟩ := H
  obtain ⟨B,Y,R⟩ := G
  refine ⟨A ∪ B,fun z m => (Finset.mem_union.mp m).elim
    (fun i => (X _ i).trans h) (Y _),?_⟩
  intro F M s z f P T
  exact R F (fun _ i => M (Finset.mem_union_right _ i)) s z f P
    (L F (fun _ i => M (Finset.mem_union_left _ i)) s z f P T)

theorem MovingInterval.limit_level (Z : LayerEnd v j) (k : j ≤ c)
    (M : Motion (o) l d j) : l ≤ c ∧ PrefixLevel a l := by
  have E := D.stuck.immediate hreg M
  have Y := D.liftable hreg Z k
  have X := mover_recurrent hreg D.stuck M (k.trans D.band.high) (by
    rintro ⟨s,z⟩
    obtain ⟨_,h,g⟩ := Z.limit hreg z.lt
    exact z.2 h g)
  have G := (Z.lt.trans E.lt).le
  exact ⟨D.band.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower D.band.top.1 Y.lt.le k) ((next_iff E).mpr X)),
    D.level.raise_test (Z.all_tests E X G le_rfl) G⟩

theorem MovingInterval.limit_block (Z : LayerEnd v j) (k : j ≤ c)
    (M : Motion (o) l d j) : NoOver a l := by
  have E := D.stuck.immediate hreg M
  have L := (D.limit_level hreg Z k M).2
  have g := Z.lt.trans_le (k.trans D.band.high)
  intro z x y Q h s
  rcases lt_or_ge x j with f|f
  · obtain ⟨s',H,u,c',_⟩ := D.cofinal_levels hreg Z f
    exact D.tail_block hreg g H _ _ _ Q u ((c'.trans E.lt).trans s)
  have Y := L.blocks (age_motion Q) h
  obtain rfl := le_antisymm Y (le_of_not_gt (E.2 (f.trans_lt Q.1)))
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨t,W⟩ := exists_covBy_of_noMaxOrder y
  exact W.lt.not_ge (L.blocks (motion_roof_age (Q.trim W) W) h)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PrefixLevel.raise_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.limit_level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.limit_block
