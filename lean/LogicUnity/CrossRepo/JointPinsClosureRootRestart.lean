import LogicUnity.CrossRepo.JointPinsClosureRootExterior
import LogicUnity.CrossRepo.JointPinsClosureRootChild

/-!
# A restart at any moving base with more than one step of reach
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

theorem RootControl.at_edge (B : RootControl j k l) (e : E n x y)
    (h : k < y n) (V : ∀ z < y n, z ≤ l)
    (M : Marked (Response n x y E E) (y n) j j)
    (Z : ∀ i ≤ n, x i ≤ k → x i = y i) : FixThrough k n x y :=
  B.fix_with e h V (fun {_ _ _ _} e' a b => B.fix e' a (V _ b)) M Z

variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.fix_at_edge (H : j ⋖ k) (R : Reach j l)
    (e : E n x y) (h : k < y n) (V : ∀ z < y n, z ≤ l)
    (W : y n < δ) (s : i < n) (g : j ≤ y i) : FixThrough k n x y := by
  have K := D.guard_high_on hreg H e h W (fun _ b v => R.lower v (V _ b)) s g
  exact (D.control hreg H R).at_edge e h V K.1 K.2

theorem ControlledBase.restart_at (H : j ⋖ k) (K : k < l) (R : IsGreatest {z | Reach j z} l)
    (L : l < s') (Y : s' ≤ δ) (V : ∀ z < s', ∀ y < z, y ≤ l) :
    RestartRegion j k l s' := by
  have T : Reach j l := R.1
  have G := H.lt.trans K
  have P (n) (x y : ℕ → Ω) (e : E n x y) (w : y n < s') (h : k < y n)
      (i) (s : i < n) (g : j ≤ y i) : FixThrough j n x y :=
    (D.fix_at_edge hreg H T e h (V _ w) (w.trans_le Y) s g).smaller H.le
  refine ⟨G,H.le,K,(PrefixLevel.base _).next H,?_,L,R,?_,
    fun _ _ _ e w _ s g _ h => P _ _ _ e w h _ s g,∅,by simp,?_⟩
  · intro n x y e h w i s g z
    have b := h.trans_le (e.shape.le _ le_rfl)
    exact (D.guard_high_on hreg H e b (w.trans_le Y)
      (fun _ p g => T.lower g (V _ w _ p)) s (g.le.trans (e.shape.le _ s.le))).2 _ s.le z
  · exact fun _ _ _ e w _ s _ _ => V _ w _ (e.shape.right _ _ s le_rfl)
  intro n x y e w b p h
  exact exterior_of_fix hreg (D.first.lo.trans (D.motion.1.trans D.roof.lt))
    R e b p h (P _ _ _ e w (K.trans h))

theorem ControlledBase.restart_succ (H : j ⋖ k) (K : k < l) (R : IsGreatest {z | Reach j z} l)
    (B : l ⋖ z') (W : z' ⋖ s') : RestartRegion j k l s' := by
  have A := (D.capped hreg (show Reach j l from R.1)).trans (D.upper hreg)
  exact D.restart_at hreg H K R (B.lt.trans W.lt)
    (le_of_not_gt (W.2 (D.stuck.room A B))) fun _ h _ g =>
      B.le_of_lt (g.trans_le (W.le_of_lt h))

theorem ControlledBase.restart_top (H : j ⋖ k) (K : k < t) (T : Reach j t) :
    RestartRegion j k t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨z',W⟩ := exists_covBy_of_noMaxOrder t
  have R : IsGreatest {z | Reach j z} t :=
    ⟨T,fun _ R => (D.capped hreg (show Reach j _ from R)).trans (D.upper hreg)⟩
  exact D.restart_succ hreg H K R W ((finite_end_bound hreg D.stuck D.least).2 z' W)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.at_edge
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.fix_at_edge
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.restart_at
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.restart_succ
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.restart_top
