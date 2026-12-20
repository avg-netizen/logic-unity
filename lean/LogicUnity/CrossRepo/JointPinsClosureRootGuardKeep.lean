import LogicUnity.CrossRepo.JointPinsClosureRootGuardException
import LogicUnity.CrossRepo.JointPinsClosureMappedSuffix

/-!
# Preserving the diagram by restoring only rows with a low pin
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

/-- A proper output in the interval whose restoration needs proof.
All smaller entries are already fixed by the chosen copy. -/
def RootPin (d k : Ω) (n : ℕ) (x : ℕ → Ω) :=
  ∃ m < n, d ≤ x m ∧ x m ≤ k

def RootFixBelow (d j k c : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → k < y n → y n < c → i < n →
    j ≤ y i → Marked (Response n x y E E) (y n) d d → RootPin d k n x → FixThrough k n x y

omit U D in
include hreg in
theorem keep_root_pin (e : E n x y) (m : On F n x y)
    (P : PosCopy s' d F f) (K : k ∈ F) (H : k ≤ f k) (W : k < y n)
    (X : ∀ a ≤ n, x a ≤ k → x a = y a)
    (T : RootPin d k n x → FixThrough k n x y) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  have r := lt_of_not_ge fun p => W.not_ge ((X _ le_rfl p).symm.le.trans p)
  by_cases A : RootPin d k n x
  · have b := A.choose_spec
    have v := (Nat.zero_le A.choose).eq_or_lt.elim
      (fun p => (congrArg x p).le.trans b.2.2)
      (fun p => (e.shape.left _ _ p b.1.le).le.trans b.2.2)
    exact mapped_suffix hreg P e m (T A) K K le_rfl H r v
      (fun _ p => X _ p.le)
      (fun _ _ _ E A B _ _ => through_head E (A.trans B.symm) (H.trans_eq A.symm))
  have L (a) (h : a ≤ n) (b : x a ≤ k) : x a < d := by
    have v := h.lt_of_ne fun p => r.not_ge ((congrArg x p).ge.trans b)
    exact lt_of_not_ge fun l => A ⟨_,v,l,b⟩
  apply (P.keep _ _ _ e m).congr
  · intro a h
    change f (x a) = restoreThrough k f (x a)
    unfold restoreThrough
    split
    · exact P.fix _ (m _ h).1 (L _ h (by assumption))
    rfl
  intro a h
  change f (y a) = restoreThrough k f (y a)
  unfold restoreThrough
  split
  · next b =>
      have g := (e.shape.le _ h).trans b
      exact P.fix _ (m _ h).2 ((X _ h g).symm.trans_lt (L _ h g))
  rfl

theorem RootGuard.keep (B : l ≤ t)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (O : o ∈ F) (A : d ∈ F) (J : j ∈ F) (K : k ∈ F) (X : j ≤ f j)
    (L : f d ≤ k) (T : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c)
    (I : RootFixBelow d j k c) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  have R := D.raise P.mono J K X
  by_cases Z : ∃ i < n, j ≤ y i
  · obtain ⟨i,p,z⟩ := Z
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact keep_root_pin hreg e m P K R h (D.row e h T p z M).2 (I e h W p z M)
    have N := QuietObstruction.exceptional hreg U e ((T.trans B).trans_lt U.base.bound)
      p (D.low.trans z) ((e.shape.right _ _ p le_rfl).le.trans (T.trans B)) M
    exact D.keep_exception hreg U B e m P O A K R L V p h N
  push Not at Z
  have H := R.trans_lt (P.mono _ K _ (m _ le_rfl).2 h)
  exact restore_lower D.finite e m h Z (D.reach.lower (D.finite.le.trans h.le) T)
    (D.reach.lower (D.finite.le.trans H.le) V) H (restore_order P.mono K R)
    (P.keep _ _ _ e m) K R P.mono

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.keep_root_pin
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.keep
