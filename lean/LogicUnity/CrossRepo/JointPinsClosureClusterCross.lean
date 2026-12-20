import LogicUnity.CrossRepo.JointPinsClosureChainPassage

/-!
# A second way to preserve exceptions when the lower start moves upward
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
variable (U : QuietObstruction q d t δ) (D : RootGuard (botElem hreg) d j k l)
include U D

theorem RootGuard.cross_exception (B : l ≤ t)
    (P : PosCopy s' d F f) (O : o ∈ F) (A : d ∈ F) (K : k ∈ F)
    (H : k ≤ f k) (L : RowGuard d (f d) l δ) (M : Motion (o) a d b) (Y' : b ≤ t) (g : k < b)
    (X : a ∈ F) (Y : b ∈ F) (v : f a ≤ l) : Motion (o) (f a) d (f b) := by
  have N := M.map P O A Y X
  rw [P.fix _ O M.lo] at N
  have r := H.trans_lt (P.mono _ K _ Y g)
  have z := D.finite.le.trans r.le
  have Z := D.low.trans z
  have R : Reach (f d) (f b) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower M.1.le Y') (fun _ _ => ⟨A,Y⟩)
  have T := L N.2 (v.trans_lt (B.trans_lt U.base.bound)) (i:=1) (by decide)
    N.1.le (N.hi.le.trans v) R
  exact (QuietObstruction.exceptional hreg U N.2 (v.trans_lt (B.trans_lt U.base.bound))
    (i:=1) (by decide) Z (N.hi.le.trans (v.trans B))
    (fun Q => N.1.ne ((T Q).2 1 (by decide) le_rfl))).motion

theorem RootGuard.keep_cross (B : l ≤ t)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (O : o ∈ F) (A : d ∈ F) (K : k ∈ F)
    (H : k ≤ f k) (L : RowGuard d (f d) l δ) (v : f (y n) ≤ l) (s : i < n)
    (W : k < y n) (T : y n ≤ t) (G : RootException (o) d n x y i) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  have b := D.low.trans D.finite.le
  have h := G.motion
  have g := ((U.immediate hreg h).le_of_lt W).lt_of_ne fun p =>
    D.safe ⟨_,p.symm ▸ h⟩
  have N := D.cross_exception hreg U B P O A K H L h (h.hi.le.trans T) g (m _ le_rfl).2 (m _ s.le).2 v
  have X (z) (p : z ≤ k) : restoreThrough k f z = z := if_pos p
  have Y : restoreThrough k f (y n) = f (y n) := if_neg W.not_ge
  have Z : restoreThrough k f (y i) = f (y i) := if_neg g.not_ge
  refine U.universal hreg (image_shape e.shape (restore_order P.mono K H) m)
    (by simp only [Function.comp_apply,Y,Z]; exact N)
    (Y.le.trans (v.trans B)) s ?_ ((X _ (G.anchor.trans b)).le.trans G.anchor) ?_
  · change d ≤ restoreThrough k f (x i)
    rcases le_or_gt (x i) k with w|w
    · exact G.lower.trans_eq (X _ w).symm
    rw [show restoreThrough k f (x i) = f (x i) from if_neg w.not_ge]
    exact b.trans (H.trans (P.mono _ K _ (m _ s.le).1 w).le)
  intro a p r
  obtain ⟨b',c⟩ := G.prior a p r
  exact ⟨congrArg _ b',(X _ (c.le.trans b)).trans_lt c⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.cross_exception
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.keep_cross
