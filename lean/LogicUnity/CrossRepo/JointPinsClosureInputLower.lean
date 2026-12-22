import LogicUnity.CrossRepo.JointPinsClosureInputEqual

/-!
# Finite copying across an adjacent pair with a flat lower point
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

/-- All proper coordinates below the lower point are held fixed.
The two terminal values may descend together or separately. -/
theorem FlatRoof.drop_pair (L : FlatRoof b j) (R : Reach b j)
    (e : E n x y) (m : On F n x y) (P : OrderOn F f)
    (K : j ⋖ y n) (X : Reach j (y n)) (Y : Reach (f j) (f (y n)))
    (G : b ≤ f j) (H : f (y n) ≤ y n)
    (Z : ∀ z ∈ F, z < j → f z = z ∧ z < f j)
    (A : ∀ i < n, y i < j) :
    E n (f ∘ x) (f ∘ y) := by
  classical
  have M := image_shape e.shape P m
  have W : f (x n) ≤ f (y n) := M.le _ le_rfl
  have T (i) (h : i < n) := (Z _ (m i h.le).1 ((e.shape.le _ h.le).trans_lt (A _ h))).1
  have U (i) (h : i < n) := Z _ (m i h.le).2 (A _ h)
  have Q (B : At n x y (f (x n)) (f (y n))) : E n (f ∘ x) (f ∘ y) := by
    refine B.congr ?_ ?_ <;> intro s p <;> rcases p.eq_or_lt with rfl|p
    exacts [Function.update_self ..,(Function.update_of_ne p.ne _ _).trans (T _ p).symm,
      Function.update_self ..,(Function.update_of_ne p.ne _ _).trans (U _ p).1.symm]
  rcases lt_or_ge (x n) j with h|h
  · have V := (Z _ (m _ le_rfl).1 h).1
    exact Q (e.weaken V.ge W H (fun _ p => (U _ p).2.trans_le (reach_le Y)) (.inr V))
  have F' : Reach (f (x n)) (f (y n)) ∧ f j ≤ f (x n) := by
    rcases (e.shape.le _ le_rfl).eq_or_lt with v|v
    · rw [v]
      exact ⟨reach_refl _,reach_le Y⟩
    rw [(K.le_of_lt v).antisymm h]
    exact ⟨Y,le_rfl⟩
  by_cases N : ∃ i < n, x i < y i
  · obtain ⟨i,s,V⟩ := N
    have p := Nat.zero_lt_of_lt s
    have C' := shorten_terminal e p X h A le_rfl le_rfl K.le
    have low (a) (l : a < n) : y a < b := by
      refine lt_of_not_ge fun r => V.ne ?_
      have E' := L _ _ _ C' (Function.update_self ..) (Function.update_self ..) a l
        (by rwa [Function.update_of_ne l.ne]) i s.le
      simpa [s.ne] using E'
    exact Q (shorten_terminal e p (reach_trans R X) ((reach_le R).trans h)
      low (G.trans F'.2) W H)
  refine ((E.refl M.left).lift (c:=f (y n)) F'.1).congr (fun _ _ => rfl) ?_
  intro i p
  rcases p.eq_or_lt with rfl|p
  · exact Function.update_self ..
  rw [Function.update_of_ne p.ne]
  exact congrArg f ((e.shape.le i p.le).eq_or_lt.resolve_right fun v => N ⟨_,p,v⟩)

theorem RootException.copy (A : RootException z' b n x y i) (s : i < n)
    (e : E n x y) (m : On F n x y) (P : OrderOn F f)
    (W : ∀ z ∈ F, z ≤ b → f z = z)
    (I : ∀ z ∈ F, b ≤ z → b ≤ f z) (K : f (y i) ⋖ f (y n)) (D : DirectPin b (f (y i)) (f (y n))) :
    E n (f ∘ x) (f ∘ y) := by
  have H := I _ (m _ s.le).1 A.lower
  refine D.universal (image_shape e.shape P m) K s H
    ((W _ (m _ (Nat.zero_le n)).1 A.anchor).le.trans A.anchor) ?_
  intro r l h
  obtain ⟨E',V⟩ := A.prior r l h
  exact ⟨congrArg f E',(W _ (m _ l.le).2 V.le).trans_lt V⟩

#print axioms FlatRoof.drop_pair
#print axioms RootException.copy

end LogicUnity.CrossRepo.JointPinsClosure
