import LogicUnity.CrossRepo.JointPinsClosureInnerCluster
import LogicUnity.CrossRepo.JointPinsClosureMotionLow

/-!
# Rigidity at a first cofinal point and markers approaching it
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

include hreg in
theorem RootControl.rigid (D : RootControl j j l) (g : j < l) : InputRigid (o) j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  intro z y M
  have V := (D.row (i:=1) (M.trim H).2 H.lt (le_of_not_gt (H.2 g))
    (by decide) le_rfl).2 1 (by decide) M.1.le
  exact M.1.ne V

include hreg in
theorem InnerControl.rigid (D : InnerControl j k) (h : k < l) (R : Reach k l) :
    InputRigid (o) k := by
  obtain ⟨_,_,_,_,B,T,_⟩ := D
  exact T.rigid hreg (h.trans_le (B.2 R))

include hreg in
theorem InnerControl.no_action (D : InnerControl j k) (N : ¬ReachCofinal k k)
    (R : Reach k l) (M : AnyMotion (o) k l) : False := by
  obtain ⟨_,M⟩ := M
  exact N (motion_cofinal hreg (D.rigid hreg M.1 R) R M)

variable (D : InnerCluster hreg q d a p c t δ b r u w v j l)
include D

theorem InnerCluster.rigid : InputRigid (o) l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,H⟩ := exists_covBy_of_noMaxOrder l
  intro s' b M
  obtain ⟨z,g,_,m,R,_,_,_,_,T,B,_⟩ := D.unbounded hreg M.1
  have Y := T.2 (reach_trans R (D.cofinal.advance D.lt H))
  have V := (B.row (i:=1) (M.trim H).2 (m.trans H.lt) Y (by decide)
    m.le).2 1 (by decide) g.le
  exact M.1.ne V

theorem InnerCluster.mark_below (e : E n x y) (s : i < n) (h : l ≤ x i)
    (V : Reach l (y i)) (g : j < k) (m : k < l) (R : Reach k l) :
    Marked (Response n x y E E) (y n) k k := by
  have Z := reach_trans R V
  have Y := row_system hreg e s ((botElem_le hreg _).trans_lt g)
    (Z.lower (m.le.trans h) (e.shape.le _ s.le))
  have T := D.inner_before hreg g m
  exact (Y.dichotomy hreg (T.rigid hreg m R)).resolve_right fun W =>
    T.no_action hreg (D.first_cofinal _ (D.roof.lt.trans g) m) Z ⟨_,W.2⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerControl.rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerControl.no_action
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.mark_below
