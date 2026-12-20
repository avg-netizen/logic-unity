import LogicUnity.CrossRepo.JointPinsClosureChainBefore

/-!
# Transporting the row condition and quietness to a child start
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
variable (U : QuietObstruction q d t δ) (D : ChainBefore d p j δ)
variable (A : ReachParent p j) (Yp : RowGuard d p t δ)

theorem ReachParent.mark (A : ReachParent p j) (e : E n x y)
    (s : i < n) (g : j ≤ x i) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) p p) :
    Marked (Response n x y E E) (y n) j j := by
  classical
  obtain ⟨F,L,W⟩ := M
  let B := {p,j,y i} ∪ F
  have h := e.shape.right _ _ s le_rfl
  have v := (reach_le R).trans_lt h
  refine ⟨B,?_,?_⟩
  · intro z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [A.lt.trans v,v,h,L _ m]
  intro G f Q I
  have J : j ∈ G := I (by simp [B])
  have Y : y i ∈ G := I (by simp [B])
  have H : Reach (f j) (f (y i)) := Q.keep _ _ _ R (fun _ _ => ⟨J,Y⟩)
  rw [Q.pin _ s.le Y] at H
  have X := W _ _ Q (fun _ m => I (by simp [B,m]))
  have V := X.trans_lt (Q.mono _ (I (by simp [B])) _ J A.lt)
  exact le_of_not_gt fun l => A.gap _ V l (H.lower l.le g)

include U D A Yp hreg

theorem ChainBefore.row (G : d ≤ p) (B : j ≤ t) : RowGuard d j t δ := by
  intro n x y i e V s g v R M
  obtain ⟨L,Q⟩ := Yp e V s (A.lt.le.trans g) v (reach_trans A.reach R) M
  have b := g.trans_lt (e.shape.right _ _ s le_rfl)
  have K (m) (r : m < n) (w : x m < j) : x m = y m :=
    (le_or_gt (x m) p).elim (Q _ r.le)
      (fun l => D.fixed hreg U e V b.le (.inl b) r G l.le w B M L)
  have J := le_of_not_gt fun h => h.not_ge (g.trans_eq (K _ s h).symm)
  have T := A.mark e s J R L
  refine ⟨T,?_⟩
  intro m r a
  rcases a.eq_or_lt with t|t
  · exact marked_finite e T r (t.symm ▸ FiniteLayer.base _)
  exact K _ (r.lt_of_ne fun h => (J.trans_lt (e.shape.left _ _ s le_rfl)).not_ge
    ((congrArg x h).ge.trans a)) t

theorem ChainBefore.lift (G : d ≤ p) (B : j ≤ t) (N : ¬Step j) : LiftableRoof p j := by
  refine ⟨A.lt,?_,A.gap⟩
  intro n x y e H i s g
  have V := H.trans_lt (B.trans_lt U.base.bound)
  have h := ((e.shape.right _ _ s le_rfl).trans_eq H).le
  have v := h.trans B
  have M : Marked (Response n x y E E) (y n) d d := by
    by_contra W
    have X := QuietObstruction.exceptional hreg U e V s (G.trans g) v W
    exact N ⟨_,H ▸ U.immediate hreg X.motion⟩
  obtain ⟨L,Q⟩ := Yp e V s g v (A.reach.lower g h) M
  have X := le_of_not_gt fun r => r.not_ge (g.trans_eq (Q _ s.le r.le).symm)
  intro m r
  rcases r.eq_or_lt with rfl|r
  · exact D.terminal hreg U e V H N s G X B M L
  rcases le_or_gt (x m) p with z|z
  · exact Q _ r.le z
  exact D.fixed hreg U e V H.ge (.inr N) r G z.le
    (((e.shape.le _ r.le).trans_lt (e.shape.right _ _ r le_rfl)).trans_eq H) B M L

omit U D A Yp in
theorem LiftableRoof.quiet (L : LiftableRoof p j) (R : Reach p j)
    (Q : QuietRoof q p) : QuietRoof q j := by
  intro n x y e H i s g
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun h => ?_
  rcases lt_or_ge (y i) p with k|k
  · have M := descend hreg e (show Reach p (y n) from H.symm ▸ R) s k h
    exact h.ne (Q _ _ _ M.2 rfl 1 (by decide) g)
  exact h.ne (L.proper _ _ _ e H _ s k i s.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachParent.mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.row
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.lift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LiftableRoof.quiet
