import LogicUnity.CrossRepo.JointPinsClosureTailPrefix

/-!
# Keeping a fixed lower part while compressing a finite interval

The upper part is copied by f. A further marked point remains
strictly above all low test values, so those values may stay
unchanged. Rows with no upper proper input transfer along a reach.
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


variable {F G : Finset Ω} {f : Ω → Ω} {i : ℕ}

structure LayerMap (q b d a : Ω) (F G : Finset Ω) (f : Ω → Ω) : Prop where
  copy : PosCopy a (o) G f
  inside : ∀ z, q ≤ z → z ≤ b → z ∈ G
  low : d < q
  mark : d ∈ G
  top : f b = q
  point : ∀ z ∈ F, z < q → z < f d
  bound : ∀ z ∈ F, z ≤ b
  lt : q < b

def lowerPart (q : Ω) (f : Ω → Ω) (z : Ω) := if z < q then z else f z

namespace LayerMap

variable (L : LayerMap hreg q b d a F G f)

include L in
theorem entry (m : i ≤ n) (e : E n x y) (M : On F n x y) (v : q ≤ x i) :
    x i ∈ G ∧ y i ∈ G :=
  ⟨L.inside _ v (L.bound _ (M _ m).1),
    L.inside _ (v.trans (e.shape.le _ m)) (L.bound _ (M _ m).2)⟩

include L in
theorem high (m : p ∈ F) (u : q ≤ p) : f d < f p ∧ f p ≤ q := by
  have j := L.bound _ m
  have k := L.inside _ u j
  refine ⟨L.copy.mono _ L.mark _ k (L.low.trans_le u),?_⟩
  rcases j.eq_or_lt with e|e
  · exact ((congrArg f e).trans L.top).le
  exact ((L.copy.mono _ k _ (L.inside _ L.lt.le le_rfl) e).trans_eq L.top).le

include L in
theorem mono : OrderOn F (lowerPart q f) := by
  intro x i y j k
  simp only [lowerPart]
  split_ifs with l r r
  · exact k
  · exact (L.point _ i l).trans (L.high hreg j (le_of_not_gt r)).1
  · exact (l (k.trans r)).elim
  exact L.copy.mono _ (L.inside _ (le_of_not_gt l) (L.bound _ i))
    _ (L.inside _ (le_of_not_gt r) (L.bound _ j)) k

include L in
theorem high_keep (e : E n x y) (M : On F n x y) (P : q ≤ x 0) :
    E n (lowerPart q f ∘ x) (lowerPart q f ∘ y) := by
  have k (i) (j : i ≤ n) : q ≤ x i := by
    rcases Nat.eq_zero_or_pos i with rfl|l
    exacts [P,P.trans (e.shape.left _ _ l j).le]
  have W := L.copy.keep _ _ _ e (fun _ j => L.entry hreg j e M (k _ j))
  exact W.congr (fun _ j => (show lowerPart q f _ = _ from if_neg (k _ j).not_gt).symm)
    (fun _ j => (show lowerPart q f _ = _ from if_neg
      ((k _ j).trans (e.shape.le _ j)).not_gt).symm)

include L in
theorem low_keep (D : LongRigid (o) q) (U : FiniteLayer q b)
    (e : E n x y) (M : On F n x y) (J : ∀ i < n, y i < q)
    (k : q ≤ y n) :
    E n (lowerPart q f ∘ x) (lowerPart q f ∘ y) := by
  have Y := L.bound _ (M _ le_rfl).2
  have A := L.high hreg (M _ le_rfl).2 k
  have G (i) (h : i < n) := (e.shape.le _ h.le).trans_lt (J i h)
  have Z (i) (h : i < n) := (L.point _ (M _ h.le).2 (J i h)).trans A.1
  rcases lt_or_ge (x n) q with l|l
  · have r := (L.point _ (M _ le_rfl).1 l).trans A.1
    have W := e.weaken le_rfl r.le (A.2.trans k) Z (.inr rfl)
    refine W.congr ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
    · simp [lowerPart,l]
    · simp [h.ne,lowerPart,G _ h]
    · simp [lowerPart,k.not_gt]
    simp [h.ne,lowerPart,J _ h]
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · exact L.high_keep hreg e M l
  have Q := L.inside _ le_rfl L.lt.le
  have V : Reach (f q) (f b) :=
    L.copy.keep _ _ _ (D.2 _ U) (fun _ _ => ⟨Q,L.inside _ L.lt.le le_rfl⟩)
  rw [L.top] at V
  have R : Reach (f q) (y n) := E.comp V (D.2 _ (U.lower k Y))
  have B := image_shape e.shape (L.mono hreg) M
  have t := B.le _ le_rfl
  simp only [Function.comp_apply,lowerPart,if_neg k.not_gt,if_neg l.not_gt] at t
  have H : f q ≤ f (x n) := l.eq_or_lt.elim (fun h => (congrArg f h).le)
    (fun h => (L.copy.mono _ Q _ (L.inside _ l (L.bound _ (M _ le_rfl).1)) h).le)
  have C' := L.copy.mono _ L.mark _ Q L.low
  have W := shorten_terminal e pos R ((show f q ≤ q from V.shape.le _ le_rfl).trans l)
    (fun _ j => (L.point _ (M _ j.le).2 (J _ j)).trans C') H t (A.2.trans k)
  refine W.congr ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
  · simp [lowerPart,l.not_gt]
  · simp [h.ne,lowerPart,G _ h]
  · simp [lowerPart,k.not_gt]
  simp [h.ne,lowerPart,J _ h]

end LayerMap

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LayerMap.low_keep
