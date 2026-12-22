import LogicUnity.CrossRepo.JointPinsClosureSpineFirst

/-!
# Use the marker at the least input to rule out a crossing pin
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

include hreg in
/-- Crossing the limit by a pinned pair is impossible once
the upper image is marked. -/
theorem GuardTail.no_cross (U : QuietObstruction q d t δ)
    (D : GuardTail d j t δ) (T : DirectPin a w k) (G : d < a) (K : a < j)
    (R : Reach j w) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,H⟩ := exists_covBy_of_noMaxOrder j
  have M := (T.pull R K H).motion G K
  have V := U.room D.bound H
  have Y := QuietObstruction.anchored hreg U le_rfl M V D.bound
  exact K.not_ge (D.floor M.2 V (i:=1) (by decide) le_rfl D.bound (reach_refl _) Y)

variable (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
variable (T : SpineTests d p j c) (M : AnyMotion (botElem hreg) d j)
include U D T M hreg


theorem SpineTests.pin_block (H : DirectPin j w k) (h : j < w) (K : w ⋖ k)
    (V : IsGreatest {v | Reach j v} l) (Y : ClusterBound d p j w c) :
    ClusterBound d p j j c := by
  classical
  have W := le_of_not_gt (K.2 (D.taller hreg U M H h V))
  have Z := T.low V.1
  obtain ⟨a,u,Q,_⟩ := D.cofinal.shared U D.low D.bound
  obtain ⟨b,g,r,B,_⟩ := D.tail _ (max_lt T.smaller Q.below)
  have g' := (le_max_left _ _).trans_lt g
  obtain ⟨v,x,G,N,A⟩ := T.earlier _ g' r B
  obtain ⟨L,L',F'⟩ := Y
  let P' := {b,j,w,k} ∪ (G ∪ L)
  refine ⟨P',?_,?_⟩
  · intro z m
    simp only [P',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m|m
    exacts [r.trans (h.trans ((K.lt.trans_le W).trans Z)),h.trans ((K.lt.trans_le W).trans Z),
      (K.lt.trans_le W).trans Z,W.trans_lt Z,(N _ m).trans_lt x,L' _ m]
  intro F s f I P fd fp
  apply le_of_not_gt
  intro fj
  have j' : j ∈ F := I (by simp [P'])
  have fb := A (fun _ m => I (by simp [P',m])) P fd fp
  have fw := F' (fun _ m => I (by simp [P',m])) P fd fp
  have t := fb.trans_lt (P.mono _ (I (by simp [P'])) _ j' r)
  have H' := H.map P j' (I (by simp [P'])) (I (by simp [P']))
  have u := Q.sub (((le_max_right _ _).trans_lt g).trans t).le fj.le H'.reach
  exact D.no_cross hreg U H' (T.base.trans_lt (g'.trans t)) fj
    ((Q.closed hreg D.cofinal).lower fw u)

theorem SpineTests.unrestricted : AnchoredBefore d p j c := by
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
  exact T.pin_block hreg U D M H h K V Y

theorem SpineTests.sibling_child (E : SiblingPins j) (P' : DirectPin j v k)
    (h : j < v) (K : v ⋖ k) : AnchoredBefore d p v c := by
  classical
  have X (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D.low).le D.bound) R)
  obtain ⟨l,V⟩ := bounded_reach_top X
  have A := E.parent P' h
  obtain ⟨A₀,A₁,A₂⟩ := E.last.stamp hreg P' h K
  have L := T.low V.1
  have B := le_of_not_gt (K.2 (D.taller hreg U M P' h V))
  obtain ⟨a,W,G,N,Y⟩ := T.unrestricted hreg U D M
  obtain ⟨z,R,H,Q,Z⟩ := T.last hreg U D M V
  let F' := {j,v,k,l} ∪ (G ∪ (H ∪ A₀))
  apply ClusterBound.anchor _ (K.lt.trans (B.trans_lt L))
  refine ⟨F',?_,?_⟩
  · intro x i
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl)|i|i|i
    exacts [h.trans (K.lt.trans (B.trans_lt L)),K.lt.trans (B.trans_lt L),
      B.trans_lt L,L,(N _ i).trans_lt W,(Q _ i).trans_lt R,(A₁ _ i).trans_lt (B.trans_lt L)]
  intro F s f I P fd fp
  apply le_of_not_gt
  intro fv
  have J : j ∈ F := I (by simp [F'])
  have Y' : v ∈ F := I (by simp [F'])
  have L' : l ∈ F := I (by simp [F'])
  have fj := Y (fun _ i => I (by simp [F',i])) P fd fp
  have fl := Z (fun _ i => I (by simp [F',i])) P fd fp
  have g := P.mono _ J _ Y' h
  have Q' : Reach (f j) (f l) := P.keep _ _ _ (show Reach j l from V.1)
    (fun _ _ => ⟨J,L'⟩)
  rcases fj.eq_or_lt with e|r
  · exact fv.not_ge (A₂ (fun _ i => I (by simp [F',i])) P e.symm)
  exact A.gap _ r (g.trans fv) (Q'.lower (g.trans fv).le (K.le.trans (B.trans fl)))

#print axioms GuardTail.no_cross
#print axioms SpineTests.unrestricted
#print axioms SpineTests.sibling_child

end LogicUnity.CrossRepo.JointPinsClosure
