import LogicUnity.CrossRepo.JointPinsClosureEntryLift

/-!
# Restriction to the base of a finite layer

A moved finite input can be pulled back to a fixed proper occurrence
of q. When its successor slides, all earlier pairs were fixed.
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
variable {i : ℕ}

theorem TerminalLift.trans (L : TerminalLift q p) (B : TerminalLift p b)
    (u : q ≤ p) : TerminalLift q b := by
  classical
  intro n x y e g
  have T (z) (h : z ≤ q) :
      Function.update id p b (Function.update id q p z) = Function.update id q b z := by
    rcases h.eq_or_lt with rfl|h
    · simp
    simp [h.ne,(h.trans_le u).ne]
  have G (i) (h : i ≤ n) : y i ≤ q := h.eq_or_lt.elim
    (fun t => (congrArg y t).le.trans g) (fun t => (e.shape.right _ _ t le_rfl).le.trans g)
  have V : Function.update id q p (y n) ≤ p := by
    rcases g.eq_or_lt with h|h
    · simp [h]
    simpa [h.ne] using (h.le.trans u)
  exact (B _ _ _ (L _ _ _ e g) V).congr
    (fun _ h => T _ ((e.shape.le _ h).trans (G _ h))) (fun _ h => T _ (G _ h))

include hreg in
theorem TerminalLift.finite (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q) (l : p ≤ a)
    (U : FiniteLayer q b) : TerminalLift q b := by
  rcases U.le.eq_or_lt with rfl|h
  · intro n x y e _
    have V : Function.update id q q = (id : Ω → Ω) := Function.update_eq_self ..
    simpa only [V,Function.id_comp] using e
  exact L.trans (terminal_finite hreg A u I l U (le_of_not_gt (u.2 h))) u.le

theorem base_shape (u : q ⋖ p) (e : E n x y) (j : i < n)
    (X : x i = q) (Y : q < y i) (w : y i ⋖ y n) (D : ∀ k < i, y k < q) :
    Shape n (Function.update x n p) (Function.update (Function.update y i q) n p) := by
  have I (k) (h : k < n) : k ≤ i := le_of_not_gt fun v =>
    w.2 (e.shape.right _ _ v h.le) (e.shape.right _ _ h le_rfl)
  have U (k) (h : k < n) : x k < p := by
    rcases (I _ h).eq_or_lt with rfl|t
    · exact X.trans_lt u.lt
    exact (e.shape.le _ h.le).trans_lt ((D _ t).trans u.lt)
  have V (k) (h : k < n) : Function.update y i q k < p := by
    rcases (I _ h).eq_or_lt with rfl|t
    · simpa using u.lt
    exact (Function.update_of_ne t.ne q y).trans_lt ((D _ t).trans u.lt)
  have W := (le_of_not_gt (u.2 Y)).trans_lt w.lt
  have B := (le_of_not_gt (u.2 (X.symm.trans_lt (e.shape.left _ _ j le_rfl))))
  refine ⟨update_inc e.shape.left B U,update_inc
    (update_inc e.shape.right Y.le D)
    (W.le.trans_eq (Function.update_of_ne j.ne' _ _).symm) V,?_⟩
  · intro k h
    rcases h.eq_or_lt with rfl|h
    · simp
    rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
    rcases (I _ h).eq_or_lt with rfl|t
    · simp [X]
    rw [Function.update_of_ne t.ne]
    exact e.shape.le _ h.le

theorem TerminalLift.fixed_prior (L : TerminalLift q (y i)) (u : q ⋖ p)
    (A : CanSlideUp a p) (e : E n x y) (j : i < n)
    (X : x i = q) (Y : q < y i) (w : y i ⋖ y n) (D : ∀ k < i, y k < q) :
    ∀ k < i, x k = y k := by
  let Z := Function.update (Function.update y i q) n p
  let W := Function.update x n p
  have zi : Z i = q := by simp [Z,j.ne]
  have wi : W i = q := by simp [W,j.ne,X]
  have t : Z i ⋖ Z n := by simpa [zi,Z,j.ne] using u
  have G : EntryLift q (Z i) (y i) := zi.symm ▸ L.entry Y.le le_rfl
  have V := G.pull e j X (base_shape u e j X Y w D) t wi
    (fun k h => ⟨D _ h,Function.update_of_ne (h.trans j).ne _ _,
      by simp [Z,h.ne,(h.trans j).ne]⟩)
  intro k b
  have K := slide_before A u V b j wi zi
  simpa [Z,W,b.ne,(b.trans j).ne] using K

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.finite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.fixed_prior
