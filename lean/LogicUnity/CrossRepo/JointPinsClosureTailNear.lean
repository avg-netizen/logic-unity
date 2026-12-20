import LogicUnity.CrossRepo.JointPinsClosureTailMove

/-!
# All finite roofs under a rooted copy

If every proper input is low, the image row can be shortened
directly. Along with the fixed and last-moving cases this settles
every row whose roof lies in the finite interval.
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


open JointPinsSuccInsertInduction (CanSlideUp)
variable {F : Finset Ω} {f : Ω → Ω} {r : Ω}

theorem RootMap.tail_low (B : RootMap q a r F f) (D : LongRigid (o) q)
    (e : E n x y) (M : On F n x y) (U : FiniteLayer q (y n))
    (L : ∀ i < n, y i < q) :
    E n (tailReset q f ∘ x) (tailReset q f ∘ y) := by
  have W := B.copy.keep _ _ _ e M
  have g := B.lower (M _ le_rfl).2 U
  have J (i) (j : i < n) := (e.shape.le _ j.le).trans_lt (L i j)
  have h (i) (j : i < n) : f (y i) < q :=
    (B.copy.mono _ (M _ j.le).2 _ B.root (L _ j)).trans_eq B.fixed
  rcases lt_or_ge (x n) q with k|k
  · have l := ((B.copy.mono _ (M _ le_rfl).1 _ B.root k).trans_eq B.fixed).le.trans U.le
    have T := W.weaken le_rfl l g (fun _ j => (h _ j).trans_le U.le) (.inr rfl)
    refine T.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp [tail_before k]
    · simp [j.ne,tail_before (J _ j)]
    · simp [tail_in U]
    simp [j.ne,tail_before (L _ j)]
  have V := U.lower k (e.shape.le _ le_rfl)
  rcases Nat.eq_zero_or_pos n with rfl|b
  · refine e.congr ?_ ?_ <;> intro i h <;> interval_cases i
    exacts [(tail_in V).symm,(tail_in U).symm]
  have R := B.reach (M _ le_rfl).2 (D.2 _ U)
  have K := k.trans (B.lower (M _ le_rfl).1 V)
  have T := shorten_terminal W b R K h k (e.shape.le _ le_rfl) g
  refine T.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [tail_in V]
  · simp [j.ne,tail_before (J _ j)]
  · simp [tail_in U]
  simp [j.ne,tail_before (L _ j)]

include hreg in
theorem RootMap.keep_near (B : RootMap q a r F f) (D : LongRigid (o) q)
    (A : CanSlideUp c p) (w : q ⋖ p)
    (e : E n x y) (M : On F n x y) (U : NearLayer q (y n)) :
    E n (tailReset q f ∘ x) (tailReset q f ∘ y) := by
  rcases U with k|k
  · have l (i) (j : i ≤ n) : y i < q := by
      rcases j.eq_or_lt with rfl|t
      exacts [k,(e.shape.right _ _ t le_rfl).trans k]
    exact (B.copy.keep _ _ _ e M).congr
      (fun _ j => (tail_before ((e.shape.le _ j).trans_lt (l _ j))).symm)
      (fun _ j => (tail_before (l _ j)).symm)
  rcases layer_cases hreg A w D e k with L|Z|⟨i,T⟩
  · exact B.tail_low hreg D e M k L
  · have P := image_shape e.shape B.mono M
    exact (E.refl P.left).congr (fun _ _ => rfl) (fun _ t => congrArg _ (Z _ t))
  exact B.tail_move hreg D A w e M T

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootMap.keep_near
