import LogicUnity.CrossRepo.JointPinsClosurePinReserve

/-!
# Recovering the start test at every moving accumulation with earlier control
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
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
variable (T : ClusterTests d p j c) (M : AnyMotion (botElem hreg) d j)
include U D T M hreg

theorem ClusterTests.pin_block (H : DirectPin j w k)
    (h : j < w) (K : w ⋖ k) (V : IsGreatest {v | Reach j v} l) :
    ClusterBound d p j j c := by
  classical
  have R := D.direct_reach hreg U M H h K
  have W := V.2 R
  have Z := T.low V.1
  have Q := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans D.low).le D.bound) V.1)
  obtain ⟨b,g,r,B,_,Y,S'⟩ := D.near hreg U M T.smaller V
  obtain ⟨v,x,G,N,A⟩ := T.earlier _ g r B
  obtain ⟨L,L',F'⟩ := S'
  let P' := {b,j,w,k,l} ∪ (G ∪ L)
  refine ⟨P',?_,?_⟩
  · intro z m
    simp only [P',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [r.trans (h.trans ((K.lt.trans_le W).trans Z)),h.trans ((K.lt.trans_le W).trans Z),
      (K.lt.trans_le W).trans Z,W.trans_lt Z,Z,(N _ m).trans_lt x,(L' _ m).trans_lt Z]
  intro F s f I P fd fp
  apply le_of_not_gt
  intro fj
  have b' : b ∈ F := I (by simp [P'])
  have j' : j ∈ F := I (by simp [P'])
  have w' : w ∈ F := I (by simp [P'])
  have l' : l ∈ F := I (by simp [P'])
  have fb := A (fun _ m => I (by simp [P',m])) P fd fp
  have fl := F' (fun _ m => I (by simp [P',m])) P (fd.trans g.le) fb
  have fR : Reach (f j) (f l) := P.keep _ _ _ (show Reach j l from V.1)
    (fun _ _ => ⟨j',l'⟩)
  have t := fb.trans_lt (P.mono _ b' _ j' r)
  have u := Y.2 (reach_trans (B.lower t.le fj.le) fR)
  have X := D.rows _ (T.base.trans (g.le.trans t.le)) fj
    (fR.lower fj.le ((V.2 (reach_refl _)).trans fl)) _ V.1
  have H' := H.map P j' w' (I (by simp [P']))
  have J := P.mono _ j' _ w' h
  have A' := (P.mono _ w' _ l' (K.lt.trans_le W)).le.trans u
  have b₀ := T.base.trans_lt (g.trans t)
  have T' := H'.motion b₀ J
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,U'⟩ := exists_covBy_of_noMaxOrder (f w)
  have m := T'.trim U'
  have e := U.room (A'.trans Q) U'
  have E' := QuietObstruction.anchored hreg U le_rfl m e (A'.trans Q)
  exact J.ne ((X m.2 e (i:=1) (by decide) J.le A' H'.reach E').2 1 (by decide) le_rfl)

theorem ClusterTests.unrestricted : AnchoredBefore d p j c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X (v) (R : Reach j v) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D.low).le D.bound) R)
  obtain ⟨v,V⟩ := bounded_reach_top X
  obtain ⟨w,⟨h,Y⟩,Z⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ ClusterBound d p j w c}
    ⟨v,reach_le V.1,T.at_end hreg U D M V⟩
  have B := le_of_not_gt (Z _ ⟨reach_le V.1,T.at_end hreg U D M V⟩)
  refine ClusterBound.anchor ?_ (T.low (reach_refl j))
  rcases h.eq_or_lt with rfl|h
  · exact Y
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder w
  have H := T.first_pin hreg U D M (Reach.lower V.1 h.le B) h K Y
    (fun _ g q b => Z _ ⟨g,b⟩ q)
  exact T.pin_block hreg U D M H h K V

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.pin_block
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.unrestricted
