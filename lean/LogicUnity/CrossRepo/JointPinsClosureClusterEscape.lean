import LogicUnity.CrossRepo.JointPinsClosureClusterEndpoint

/-!
# Isolating the exceptions to row agreement in a reach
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

/-- A possible exception has an immediate roof at or above the reach
maximum. Its input is either the current start or its immediate reach child. -/
structure PinEscape (z d p w k : Ω) : Prop where
  step : w ⋖ k
  active : AnyMotion z d w
  cap : ∀ r, Reach p r → r ≤ k
  site : w = p ∨ ReachParent p w ∧ DirectPin p w k

def ConditionalRow (z d p t δ : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
    p ≤ y i → y i ≤ t → Reach p (y i) → Marked (Response n x y E E) (y n) d d →
      (Marked (Response n x y E E) (y n) p p ∧ ∀ m ≤ n, x m ≤ p → x m = y m) ∨
      PinEscape z d p (y i) (y n)

theorem RowGuard.conditional (D : RowGuard d p t δ) (z : Ω) :
    ConditionalRow z d p t δ :=
  fun {_ _ _ _} e V s g v R M => Or.inl (D e V s g v R M)

theorem PinEscape.before (D : PinEscape z' d p w k) (R : Reach p j) (N : ¬Step j) :
    j ≤ w := by
  rcases (D.cap _ R).eq_or_lt with h|h
  · exact (N ⟨_,h.symm ▸ D.step⟩).elim
  exact D.step.le_of_lt h

theorem PinEscape.unique (D : PinEscape z' d p w k) (g : p < j) (R : Reach p j)
    (N : ¬Step j) (Y : Reach j w) : w = j ∧ DirectPin p j k := by
  have L := D.before R N
  obtain ⟨A,T⟩ := D.site.resolve_left (g.trans_le L).ne'
  have W := L.eq_or_lt.resolve_right fun h => A.gap _ g h Y
  exact ⟨W.symm,W.symm ▸ T⟩

theorem PinEscape.below_limit (D : PinEscape z' d p w k) (g : p < j)
    (R : Reach p j) (Q : ReachCofinal j j) (Y : Reach j w) : False := by
  obtain ⟨u,h,b,T⟩ := Q _ g
  have N : ¬Step j := by
    rintro ⟨r,W⟩
    obtain ⟨_,X,L,_⟩ := Q _ W.lt
    exact W.2 X L
  obtain ⟨rfl,_⟩ := D.unique g R N Y
  exact ((D.site.resolve_left g.ne').1.gap _ h b T)

theorem ConditionalRow.ordinary (D : ConditionalRow (o) d p t δ)
    (N : ¬AnyMotion (o) d p) (g : d < p) : RowGuard d p t δ := by
  intro n x y i e V s b v R M
  apply (D e V s b v R M).resolve_right
  intro X
  exact N ((ChainActive.before hreg (Or.inr X.active) R g.le).resolve_left g.ne')

theorem ConditionalRow.through (D : ConditionalRow z' d p t δ) (g : p < j)
    (R : Reach p j) (N : ¬Step j) (B : j ≤ t)
    (H : ∀ k, j ⋖ k → ¬DirectPin p j k) : RowGuard d p j δ := by
  intro n x y i e V s b v X M
  apply (D e V s b (v.trans B) X M).resolve_right
  intro Y
  have E := v.antisymm (Y.before R N)
  exact H _ (E ▸ Y.step) (E ▸ (Y.site.resolve_left (g.trans_eq E.symm).ne').2)

theorem ConditionalRow.along (D : ConditionalRow z' d p t δ) (g : p < j)
    (R : Reach p j) (Q : ReachCofinal j j) (H : Reach j l) (B : l ≤ t) :
    RowGuard d p l δ := by
  intro n x y i e V s b v X M
  apply (D e V s b (v.trans B) X M).resolve_right
  intro Y
  have N : ¬Step j := by
    rintro ⟨u,U⟩
    obtain ⟨_,A,L,_⟩ := Q _ U.lt
    exact U.2 A L
  exact Y.below_limit g R Q (H.lower (Y.before R N) v)

theorem ConditionalRow.complete (D : ConditionalRow z' d p t δ)
    (R : Reach p j) (g : p < j) (N : ¬Step j) (W : ¬ReachCofinal p p) :
    RowGuard d p t δ := by
  intro n x y i e V s b v X M
  apply (D e V s b v X M).resolve_right
  intro Y
  have G := g.trans_le (Y.before R N)
  exact W ((Y.site.resolve_left G.ne').2.cofinal G)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PinEscape.before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PinEscape.unique
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PinEscape.below_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ConditionalRow.ordinary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ConditionalRow.through
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ConditionalRow.along
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ConditionalRow.complete
