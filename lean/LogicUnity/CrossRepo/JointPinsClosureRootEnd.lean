import LogicUnity.CrossRepo.JointPinsClosureRootPair

/-!
# The two ways to pass a bounded last reach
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

theorem MovingPoint.narrow_quiet (D : MovingPoint hreg q d a p c t δ b r u w v j)
    (R : Reach j k) (H : j ⋖ k) (e : E n x y) (s : i < n) (g : j ≤ x i)
    (V : y i ≤ k) : x i = y i := by
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have K := (H.le_of_lt (m.trans_le V)).antisymm g
  have W := R.lower (g.trans m.le) V
  have T := (row_system hreg e s D.first.lo ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
    ((D.motion.1.trans D.roof.lt).le.trans g)
    ((e.shape.le _ s.le).trans ((D.capped hreg W).trans (D.upper hreg))))).dichotomy hreg
      (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)
  have N := D.mark hreg e s g W (T.resolve_right fun B =>
    D.stationary hreg (g.trans_lt m) W ⟨_,B.2⟩)
  exact m.ne (marked_finite e N s.le (show FiniteLayer j (x i) by rw [K]; exact .base _))

variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.past_end (R : IsGreatest {z | Reach j z} l) (X : l < t)
    (H : j ⋖ k) (G : j < l) (Z : FreeStart u j)
    (L : j ≤ y') (W : l < z') : ExitPass hreg d a p u w v δ l y' z' := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases lt_or_ge l y' with m|m
  · refine .inl ⟨∅,by simp,?_⟩
    intro n F f _ P O B A _ U W' p _ t' Y
    have V := (D.skips hreg P O B A U W' p t').1
    have K : j ≤ f d := le_of_not_gt fun h => Z _ V h (Y.lower h.le L)
    exact le_of_not_gt fun g =>
      m.not_ge (R.2 (reach_trans (Reach.lower R.1 K g.le) Y))
  obtain ⟨s',B⟩ := exists_covBy_of_noMaxOrder l
  rcases (le_of_not_gt (B.2 W)).eq_or_lt with rfl|Q
  · refine .inr ⟨B,D.capped hreg R.1,m,?_⟩
    intro n x y i e E V s Y _
    have N := (le_of_not_gt (H.2 G)).trans_lt (W.trans_eq E.symm)
    exact (D.fix_at_edge hreg H R.1 e N (fun _ h => B.le_of_lt (h.trans_eq E)) V s
      ((L.trans_eq Y.symm).trans (e.shape.le _ s.le))).smaller
        ((D.motion.1.trans D.roof.lt).le.trans H.le)
  have X' := Reach.lower R.1 L m
  exact (D.stop hreg X' (fun _ => Z.minimal X') R G B (le_of_not_gt (B.2 X)) Q).pass hreg

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.narrow_quiet
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.past_end
