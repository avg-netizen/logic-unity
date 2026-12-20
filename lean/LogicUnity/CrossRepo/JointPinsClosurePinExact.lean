import LogicUnity.CrossRepo.JointPinsClosurePinReflect

/-!
# The first early pin misses its maximum by exactly one step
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
open JointPinsClosureClusterSite (EarlierEnds)
variable (U : QuietObstruction q d t δ) (H : EarlyPin (botElem hreg) d j w k l) (B : j ≤ t)
include hreg U H B

theorem EarlyPin.last : k ⋖ l := by
  refine ⟨H.high,?_⟩
  intro v g h
  obtain ⟨G,f,I,Y,W,K,P,_,N⟩ := H.reflect hreg U B (F:={v}) (by simpa)
  have V := I (Finset.mem_singleton_self _)
  have R : Reach (f j) (f v) := P.keep _ _ _
    (H.reaches.lower (H.lt.trans (H.up.trans g)).le h.le) (fun _ _ => ⟨Y,V⟩)
  exact (P.mono _ K _ V g).not_ge (N (H.pin.map P Y W K) (P.mono _ Y _ W H.lt) R)

theorem EarlyPin.top : IsGreatest {v | Reach j v} l := by
  refine ⟨H.reaches,?_⟩
  intro v r
  exact le_of_not_gt fun h => ((H.more r (H.high.trans h)).last hreg U B).2 H.high h

theorem EarlyPin.step : w ⋖ k := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨v,V⟩ := exists_covBy_of_noMaxOrder w
  have T := H.pin.pull (reach_refl _) H.lt V
  have q := le_of_not_gt (V.2 H.up)
  have H' : EarlyPin (o) d j w v l :=
    ⟨H.ends,H.moves,H.lt,T,H.reaches,q.trans_lt H.high⟩
  exact q.eq_of_not_lt ((H'.last hreg U B).2 · H.high) ▸ V

theorem EarlyPin.parent : ReachParent j w := by
  refine ⟨H.lt,H.pin.reach,?_⟩
  intro v g h R
  obtain ⟨G,f,I,Y,W,K,P,M,N⟩ := H.reflect hreg U B (F:={v})
    (by simpa using h.trans (H.up.trans H.high))
  have V := I (Finset.mem_singleton_self _)
  have R' : Reach (f v) (f w) := P.keep _ _ _ R (fun _ _ => ⟨V,W⟩)
  have C' := N.parent hreg U M (H.pin.map P Y W K) (P.mono _ Y _ W H.lt)
    ((P.bound _ W).le.trans B)
  exact C'.gap _ (P.mono _ Y _ V g) (P.mono _ V _ W h) R'

theorem EarlyPin.unique (T : DirectPin j v u) (g : j < v) :
    w ≤ v ∧ (u ≤ k → v = w ∧ u = k) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have y : v < u := T.shape.right 0 1 (by decide) le_rfl
  have X : w ≤ v := by
    apply le_of_not_gt
    intro h
    obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder v
    have b := le_of_not_gt (A.2 h)
    have H' : EarlyPin (o) d j v a l :=
      ⟨H.ends,H.moves,g,T.pull (reach_refl _) g A,H.reaches,b.trans_lt (H.up.trans H.high)⟩
    exact (H'.last hreg U B).2 (b.trans_lt H.up) H.high
  refine ⟨X,fun U' => ?_⟩
  have K := H.step hreg U B
  exact ⟨(K.le_of_lt (y.trans_le U')).antisymm X,U'.antisymm (le_of_not_gt (K.2 (X.trans_lt y)))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.parent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.unique
