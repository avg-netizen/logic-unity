import LogicUnity.CrossRepo.JointPinsClosurePinSingle

/-!
# Cofinal endpoint pins beneath a first violation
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

omit U B in
theorem EarlyPin.only : SinglePin j :=
  EarlierShort.single hreg (fun _ h M => (H.ends _ h M).short_pin hreg) H.moves

theorem EarlyPin.dense (g : p < j) :
    ∃ a b c, p < a ∧ a < b ∧ b ⋖ c ∧ c < j ∧ AnyMotion (o) d a ∧
      AnyMotion (o) d b ∧ ReachParent a b ∧ DirectPin a b c ∧
      IsGreatest {v | Reach a v} c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨G,f,I,Y,W,K,P,M,N⟩ := H.reflect hreg U B (F:={p})
    (by simpa using g.trans (H.lt.trans (H.up.trans H.high)))
  have T := H.pin.map P Y W K
  have x := P.mono _ Y _ W H.lt
  have z := P.mono _ W _ K H.up
  have R : Reach (f j) (f k) := P.keep _ _ _
    (H.reaches.lower (H.lt.trans H.up).le H.high.le) (fun _ _ => ⟨Y,K⟩)
  have Q := I (Finset.mem_singleton_self _)
  have L := (P.fix _ Q g).symm.trans_lt (P.mono _ Q _ Y g)
  have A := N.parent hreg U M T x ((P.bound _ W).le.trans B)
  obtain ⟨u,V⟩ := exists_covBy_of_noMaxOrder (f w)
  have E := (N (T.pull (reach_refl _) x V) x R).antisymm (le_of_not_gt (V.2 z))
  exact ⟨_,_,_,L,x,E.symm ▸ V,P.bound _ K,M,T.active hreg M x,A,T,R,fun _ h => N T x h⟩

omit U H B in
theorem one_step_pin_in_gap (gap : S < C) :
    ∃ q d a j w k l v t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a v ∧ Reach v t ∧ j < v ∧
      EarlyPin (o) d j w k l ∧ ReachParent j w ∧ w ⋖ k ∧ k ⋖ l ∧
      IsGreatest {b | Reach j b} l ∧ SinglePin j := by
  obtain ⟨q,d,a,j,v,t,δ,h,J,U,P,X,D,A,R,b,N,M,Z⟩ := early_pin_in_gap hreg gap
  unfold EndPin at Z
  push Not at Z
  obtain ⟨w,k,l,T,g,L,y⟩ := Z
  have H : EarlyPin (o) d j w k l := ⟨N,M,g,T,L,y⟩
  have B := b.le.trans (reach_le R)
  exact ⟨_,_,_,_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,b,H,H.parent hreg U B,H.step hreg U B,
    H.last hreg U B,H.top hreg U B,H.only hreg⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.only
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.dense
#print axioms LogicUnity.CrossRepo.JointPinsClosure.one_step_pin_in_gap
