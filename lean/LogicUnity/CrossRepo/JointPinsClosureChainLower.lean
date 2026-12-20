import LogicUnity.CrossRepo.JointPinsClosureChainChild

/-!
# Lowering an entire reach across ordinary and exceptional rows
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
theorem RowGuard.lower_exception (D : RowGuard d p j δ) (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (B : j ≤ t) (L : d ≤ p) (u : p ≤ k)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (O : o ∈ F) (E' : d ∈ F) (K : k ∈ F)
    (H : k ≤ f k) (X : f d ≤ p) (v : f (y n) ≤ j) (s : i < n)
    (g : k < y i) (G : RootException (o) d n x y i) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  have b := L.trans u
  have W := g.trans (e.shape.right _ _ s le_rfl)
  have T := G.motion.map P O E' (m _ s.le).2 (m _ le_rfl).2
  rw [P.fix _ O G.motion.lo] at T
  have r := u.trans (H.trans (P.mono _ K _ (m _ s.le).2 g).le)
  have h := T.hi.le.trans v
  have c := (v.trans B).trans_lt U.base.bound
  have Y := D T.2 c (i:=1) (by decide) r h (A.reach.lower r h)
  have N := (QuietObstruction.exceptional hreg U T.2 c (i:=1) (by decide)
    (L.trans r) (h.trans B) (fun M => T.1.ne ((Y M).2 1 (by decide) X))).motion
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

include hreg in
theorem RowGuard.lower_marked (D : RowGuard d j t δ) (U : QuietObstruction q d t δ)
    (B : l ≤ t) (L : d ≤ j) (R : Reach j l) (u : k < j)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (K : k ∈ F) (H : k ≤ f k) (v : y n ≤ l) (s : i < n) (g : j ≤ y i)
    (M : Marked (Response n x y E E) (y n) d d) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have r := e.shape.right _ _ s le_rfl
  have h := r.le.trans v
  have T := (D e ((v.trans B).trans_lt U.base.bound) s g (h.trans B) (R.lower g h) M).2
  obtain ⟨b,W⟩ := exists_covBy_of_noMaxOrder j
  rcases le_or_gt (y n) b with a|a
  · have E' : ∀ z ≤ n, x z = y z := by
      intro z p
      rcases le_or_gt (x z) j with l|l
      · exact T z p l
      have Y := p.eq_or_lt.elim (fun q => (congrArg y q).le.trans a)
        (fun q => (e.shape.right _ _ q le_rfl).le.trans a)
      exact (e.shape.le _ p).antisymm (Y.trans (le_of_not_gt (W.2 l)))
    exact (E.refl (image_shape e.shape (restore_order P.mono K H) m).left).congr
      (fun _ _ => rfl) (fun _ p => congrArg _ (E' _ p))
  refine keep_root_pin hreg e m P K H (u.trans (g.trans_lt r))
    (fun _ p w => T _ p (w.trans u.le)) ?_
  rintro ⟨z,p,X,Y⟩
  obtain ⟨w,C'⟩ := exists_covBy_of_noMaxOrder l
  by_cases Q : AnyMotion (o) d j
  · have Z := D.restrict L R (B.trans_lt U.base.bound) B (.inr W) (QuietObstruction.safe_succ hreg U Q W (a.le.trans (v.trans B)))
    exact (Z.fix_below hreg U B w (fun _ b => C'.le_of_lt b) e a (v.trans_lt C'.lt)
      s g M ⟨z,p,X,Y.trans (u.le.trans W.le)⟩).smaller (u.le.trans W.le)
  have Z := D.restrict L R (B.trans_lt U.base.bound) B (.inl rfl) Q
  exact (Z.fix_below hreg U B w (fun _ b => C'.le_of_lt b) e (g.trans_lt r) (v.trans_lt C'.lt)
    s g M ⟨z,p,X,Y.trans u.le⟩).smaller u.le

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.lower_exception
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.lower_marked
