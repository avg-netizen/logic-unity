import LogicUnity.CrossRepo.JointPinsClosureLayerMap

/-!
# Preservation given earlier anchor extensions

To compress a finite layer ending at b it suffices to extend
movements whose inputs are strictly earlier than b. The available
low point acts as a common anchor for all of them.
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
variable {F G : Finset Ω} {f : Ω → Ω} {i : ℕ}

def FreeTail (z q b : Ω) :=
  ∀ a, b ⋖ a → Motion z a q b → ∀ d < q, Motion d a q b

namespace LayerMap

variable (L : LayerMap hreg q b d a F G f)

include L in
theorem move_keep (D : LongRigid (o) q)
    (J : ∀ t < b, FiniteLayer q t → FreeTail (o) q t)
    (e : E n x y) (M : On F n x y) (T : MovingTail hreg q n x y i) :
    E n (lowerPart q f ∘ x) (lowerPart q f ∘ y) := by
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · exact L.high_keep hreg e M T.source.le
  have h := T.input.le
  have A := L.entry hreg T.index.le e M T.source.le
  have k := T.source.le.trans (e.shape.left _ _ T.index le_rfl).le
  have B := L.entry hreg le_rfl e M k
  have v := T.step.lt.trans_le (L.bound _ (M _ le_rfl).2)
  have U := J _ v T.input _ T.step T.bottom _ L.low
  have W := map_two (T.two hreg e D U) L.copy L.mark A.1 B.1 A.2 B.2
  refine T.prefix hreg hi (image_shape e.shape (L.mono hreg) M) (d:=f d) ?_ ?_
  · intro j r
    have z := (T.low _ r).2
    exact (show lowerPart q f (x j) = x j from if_pos z).trans_lt
      (L.point _ (M _ (r.le.trans T.index.le)).1 z)
  simpa only [lowerPart,if_neg T.source.le.not_gt,if_neg k.not_gt,
    if_neg h.not_gt,if_neg (h.trans T.step.le).not_gt] using W

include L in
theorem keep (D : LongRigid (o) q) (U : FiniteLayer q b)
    (A : CanSlideUp c p) (w : q ⋖ p)
    (J : ∀ t < b, FiniteLayer q t → FreeTail (o) q t)
    (e : E n x y) (M : On F n x y) :
    E n (lowerPart q f ∘ x) (lowerPart q f ∘ y) := by
  rcases lt_or_ge (y n) q with k|k
  · have r (i) (j : i ≤ n) : y i < q := by
      rcases j.eq_or_lt with rfl|h
      exacts [k,(e.shape.right _ _ h le_rfl).trans k]
    exact e.congr (fun _ j => (show lowerPart q f _ = _ from if_pos
      ((e.shape.le _ j).trans_lt (r _ j))).symm)
      (fun _ j => (show lowerPart q f _ = _ from if_pos (r _ j)).symm)
  rcases layer_cases hreg A w D e (U.lower k (L.bound _ (M _ le_rfl).2)) with Z|Z|⟨i,T⟩
  · exact L.low_keep hreg D U e M Z k
  · have P := image_shape e.shape (L.mono hreg) M
    exact (E.refl P.left).congr (fun _ _ => rfl) (fun _ t => congrArg _ (Z _ t))
  exact L.move_keep hreg D J e M T

end LayerMap

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LayerMap.keep
