import LogicUnity.CrossRepo.JointPinsClosureEdgePivot

/-!
# Restoring the prefix through a pivot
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

/-- For restoration only the open band above the last pin and below
the child is needed. -/
structure PivotBand (d p j r δ : Ω) : Prop where
  low : p ≤ r
  high : r < j
  fixed : d < p → ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ →
    i < n → r < y i → y i < j → Marked (Response n x y E E) (y n) d d → x i ≤ p →
    x i = y i

theorem Pivot.band (D : Pivot (o) d p j r) (Yp : SpineRow (o) d p t δ)
    (A : ReachParent p j) (B : j ≤ t) : PivotBand d p j r δ := by
  refine ⟨D.low,D.high,?_⟩
  intro L n x y i e V s h k M X
  have l := D.low.trans h.le
  have R := A.reach.lower l k.le
  exact ((Yp e V s l (k.le.trans B) R M).resolve_right
    (D.no_escape hreg L h k)).2 _ s.le X

include hreg in
theorem PivotBand.lower_exception (D : PivotBand d p j r δ) (U : QuietObstruction q d t δ)
    (B : j ≤ t) (L : d < p) (low : r ≤ k)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (O : o ∈ F) (E' : d ∈ F) (K : k ∈ F)
    (H : k ≤ f k) (X : f d ≤ p) (v : f (y n) ≤ j) (s : i < n)
    (g : k < y i) (G : RootException (o) d n x y i) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  have u := D.low.trans low
  have b := L.le.trans u
  have W := g.trans (e.shape.right _ _ s le_rfl)
  have T := G.motion.map P O E' (m _ s.le).2 (m _ le_rfl).2
  rw [P.fix _ O G.motion.lo] at T
  have r' := (low.trans H).trans_lt (P.mono _ K _ (m _ s.le).2 g)
  have r₁ := D.low.trans r'.le
  have h := T.hi.le.trans v
  have c := (v.trans B).trans_lt U.base.bound
  have N := (QuietObstruction.exceptional hreg U T.2 c (i:=1) (by decide)
    (L.le.trans r₁) (h.trans B) (fun M => T.1.ne
      (D.fixed L T.2 c (i:=1) (by decide) r' (T.hi.trans_le v) M X))).motion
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
theorem PivotBand.keep (Z' : PivotBand d p j r δ) (U : QuietObstruction q d t δ) (D : RowGuard d j t δ)
    (A : ReachParent p j) (L : d ≤ p)
    (Q : FlatRoof p j) (R : Reach j l) (w : l ≤ t)
    (P : PosCopy s' d F f) (O : o ∈ F) (E' : d ∈ F) (B : z' ∈ F) (J : j ∈ F)
    (X : f d ≤ p) (g : r ≤ z') (G : z' < j) (Z : z' ≤ f z')
    (I : ∀ z ∈ F, z < j → z ≤ z') (W : ∀ z ∈ F, z ≤ l)
    (V : ∀ z ∈ F, f z < j) (e : E n x y) (m : On F n x y) :
    E n (restoreThrough z' f ∘ x) (restoreThrough z' f ∘ y) := by
  have a := Z'.low.trans g
  rcases lt_or_ge (y n) j with h|h
  · have T (i) (g : i ≤ n) : y i < j := g.eq_or_lt.elim
      (fun t => (congrArg y t).trans_lt h) (fun t => (e.shape.right _ _ t le_rfl).trans h)
    exact e.congr (fun _ g => (show restoreThrough z' f _ = _ from
      if_pos (I _ (m _ g).1 ((e.shape.le _ g).trans_lt (T _ g)))).symm)
      (fun _ g => (show restoreThrough z' f _ = _ from if_pos (I _ (m _ g).2 (T _ g))).symm)
  have Y := W _ (m _ le_rfl).2
  by_cases T : ∃ i < n, j ≤ y i
  · obtain ⟨i,s,v⟩ := T
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact D.lower_marked hreg U w (L.trans A.lt.le) R G e m P B Z Y s v M
    have c := (Y.trans w).trans_lt U.base.bound
    have H := QuietObstruction.exceptional hreg U e c s (L.trans (A.lt.le.trans v))
      ((e.shape.right _ _ s le_rfl).le.trans (Y.trans w)) M
    rcases L.eq_or_lt with rfl|L'
    · exact ((RowGuard.base U).lower ((reach_le R).trans w)).lower_exception hreg U A ((reach_le R).trans w) L a e m P O E' B Z X
        (V _ (m _ le_rfl).2).le s (G.trans_le v) H
    exact Z'.lower_exception hreg U ((reach_le R).trans w) L' g e m P O E' B Z X
      (V _ (m _ le_rfl).2).le s (G.trans_le v) H
  push Not at T
  exact lower_flat e m P B J a G Z Q A.reach (R.lower h Y) h (V _ (m _ le_rfl).2) I T

#print axioms Pivot.band
#print axioms PivotBand.lower_exception
#print axioms PivotBand.keep

end LogicUnity.CrossRepo.JointPinsClosure
