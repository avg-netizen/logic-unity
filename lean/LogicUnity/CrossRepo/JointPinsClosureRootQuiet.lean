import LogicUnity.CrossRepo.JointPinsClosureRootShorten

/-!
# No proper pair inside an earlier interval can move at any higher roof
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
variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.no_high_motion (R : IsGreatest {z | Reach j z} l) (X : l < t)
    (M : Motion (o) s' z' y') (g : j ≤ z') (V : y' ≤ l) (W : l < s') : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have h := (D.motion.1.trans D.roof.lt).le.trans g
  have r := row_system hreg M.2 (i:=1) (by decide) D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower h (M.1.le.trans (V.trans X.le)))
  have T := (r.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)).resolve_right
    fun B => D.stationary hreg (g.trans_lt M.1) (Reach.lower R.1 (g.trans M.1.le) V) ⟨_,B.2⟩
  have N := D.mark hreg M.2 (i:=1) (by decide) g (Reach.lower R.1 (g.trans M.1.le) V) T
  rcases g.eq_or_lt with m|m
  · subst z'
    exact M.1.ne (marked_finite M.2 N (i:=1) (by decide) (FiniteLayer.base _))
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨c,C'⟩ := exists_covBy_of_noMaxOrder b
  have Q := cut_motion M B W m.le V R N
  have L := (le_of_not_gt (H.2 m)).trans_lt (M.1.trans_le V)
  have A := D.restart_succ hreg H L R B C'
  have K : ¬FixedBetween j l c := fun F =>
    M.1.ne (F _ _ _ Q.2 B.lt C'.lt 1 (by decide) m (M.1.le.trans V))
  obtain ⟨_,_,Y,Z⟩ := A.local_child hreg K
  exact (finite_end_bound hreg D.stuck D.least).1 _ _ (Y.sub.trans_lt X) _ Z

theorem ControlledBase.quiet (R : IsGreatest {z | Reach j z} l) (X : l < t)
    (e : E n x y) (s : i < n) (g : j ≤ x i) (V : y i ≤ l) (W : l < y n) :
    x i = y i := by
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun h =>
    D.no_high_motion hreg R X (descend hreg e (reach_refl _) s
      (e.shape.right _ _ s le_rfl) h) g V W

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.no_high_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.quiet
