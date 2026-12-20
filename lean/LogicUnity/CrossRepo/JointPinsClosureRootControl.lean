import LogicUnity.CrossRepo.JointPinsClosureRootLower

/-!
# Local hypotheses for restoring all parameters through a successor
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

/-- Only markedness and pin equalities are required initially. -/
structure RootControl (j k l : Ω) : Prop where
  step : j = k ∨ j ⋖ k
  reach : Reach j l
  row : ∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → k < y n → y n ≤ l →
    i < n → j ≤ y i → Marked (Response n x y E E) (y n) j j ∧
      ∀ m ≤ n, x m ≤ k → x m = y m

/-- The conclusion also restores all lower parameters of an arbitrary reply. -/
def ThroughBelow (j k l : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → k < y n → y n < l →
    i < n → j ≤ y i → FixThrough k n x y

theorem restore_fixed (e : E n x y) (m : On F n x y)
    (O : OrderOn F (restoreThrough k f))
    (T : FixThrough k n (f ∘ x) (f ∘ y)) (A : k < y n)
    (B : ∀ i ≤ n, x i ≤ k → x i = y i) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  have X := lt_of_not_ge fun h => A.not_ge ((B _ le_rfl h).symm.le.trans h)
  have Y : (restoreThrough k f ∘ y) n = f (y n) := if_neg A.not_ge
  refine unfold_E.mpr ⟨image_shape e.shape O m,?_⟩
  intro G low
  rw [Y] at low
  obtain ⟨g,P,H⟩ := T G low
  refine ⟨g,P.mono,?_,?_,fun _ h => (P.bound _ h).trans_eq
    (show restoreThrough k f (x n) = f (x n) from if_neg X.not_ge).symm,P.keep⟩
  · intro z p h
    by_cases L : x 0 ≤ k
    · exact H _ p (h.le.trans ((show restoreThrough k f (x 0) = x 0 from if_pos L).le.trans L))
    exact P.fix _ p (h.trans_eq (show restoreThrough k f (x 0) = f (x 0) from if_neg L))
  intro i h p
  by_cases L : x i ≤ k
  · have r : restoreThrough k f (x i) = x i := if_pos L
    have t : restoreThrough k f (y i) = x i := by rw [←B _ h L,r]
    exact (H _ p (t.le.trans L)).trans (t.trans r.symm)
  have t : restoreThrough k f (y i) = f (y i) :=
    if_neg (fun v => L ((e.shape.le _ h).trans v))
  exact (congrArg g t).trans ((P.pin _ h (by change f (y i) ∈ G; rw [←t]; exact p)).trans
    (show restoreThrough k f (x i) = f (x i) from if_neg L).symm)

variable (D : RootControl j k l)
include D

theorem RootControl.finite : FiniteLayer j k := by
  rcases D.step with rfl|H
  · exact FiniteLayer.base _
  exact (FiniteLayer.base _).next H

theorem RootControl.raise (P : OrderOn F f) (J : j ∈ F) (K : k ∈ F) (A : j ≤ f j) :
    k ≤ f k := by
  rcases D.step with rfl|H
  · exact A
  exact le_of_not_gt (H.2 (A.trans_lt (P _ J _ K H.lt)))

theorem RootControl.keep (e : E n x y) (m : On F n x y)
    (P : PosCopy s' a F f) (J : j ∈ F) (K : k ∈ F) (A : j ≤ f j)
    (T : y n ≤ l) (V : f (y n) ≤ l) (W : f (y n) < t)
    (U : ThroughBelow j k t) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  have B := D.raise P.mono J K A
  have O := restore_order P.mono K B
  have R := P.keep _ _ _ e m
  have Q := B.trans_lt (P.mono _ K _ (m _ le_rfl).2 h)
  by_cases Z : ∃ i < n, j ≤ y i
  · obtain ⟨i,p,z⟩ := Z
    have Y := A.trans (z.eq_or_lt.elim (fun v => (congrArg f v).le)
      (fun v => (P.mono _ J _ (m _ p.le).2 v).le))
    exact restore_fixed e m O (U R Q W p Y) h (D.row e h T p z).2
  push Not at Z
  exact restore_lower D.finite e m h Z (D.reach.lower (D.finite.le.trans h.le) T)
    (D.reach.lower (D.finite.le.trans Q.le) V) Q O R K B P.mono

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.restore_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.finite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.raise
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.keep
