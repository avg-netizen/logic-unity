import LogicUnity.CrossRepo.JointPinsFullLimitStageSamples

/-!
One signed language for the finite Laver tests and the original hull.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}
variable {C : ComposeLaws D} (l : Laver D C)
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {α : Type u₀} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra.{u₀,u₁} α}
variable (L : Leveled)
local notation "j₀" => root L
local notation "D₀" => initial L
open RealizeQiComparison (numeral index_numeral)
local notation "codeIndex" => RealizeQiComparison.index

variable {U V : Finset X}
open RealizeRestriction (record level solution output sufficient)
variable {E : EmbeddingAlgebra.{u,w} A} {J : ComposeLaws E} {gen₁ : E.A}
variable (v : Full.Pattern H A E gen₁) (laws₀ : Laver E J) {w₁ w₂ : Word X}
variable {input : A} {S : Finset ℕ}
variable {T : Set (IterUlt M)} {κ : Cardinal.{u}}
variable {p₀ : Finset ℕ → A} (u : Samples H A p₀)
inductive Request (X : Type) where
  | query (q : Query X)
  | returns (w : Word X) (S : Finset ℕ)
  | same (a b : Word X) (S : Finset ℕ)
  | agrees (a b : Word X)
  | extendsGraph (a b : Word X)

namespace Request

def scope : Request X → Finset X
  | .query q => q.scope
  | .returns w _ => w.scope
  | .same a b _ | .agrees a b | .extendsGraph a b => a.scope ∪ b.scope

def test (L : Leveled) (U : Finset X) : Request X → Bool
  | .query q => q.accept L U
  | .returns w S => w.returns L U S
  | .same a b S => Word.atSupport L U a b S
  | .agrees a b => Word.agree L U a b
  | .extendsGraph a b => (a.certificate L U).refines (b.certificate L U)

noncomputable def meaning (H : Set (IterUlt M)) (J : ComposeLaws E) (g : E.A)
    (p₀ : Finset ℕ → A) (U : Finset X) : Request X → Prop
  | .query q => q.met J (down (B:=E) g U)
  | .returns w S => (E.act (Word.atTop J g U w) (p₀ S)).val ∈ H
  | .same a b S => E.act (Word.atTop J g U a) (p₀ S) = E.act (Word.atTop J g U b) (p₀ S)
  | .agrees a b => ∀ x : A, x.val ∈ H → E.act (Word.atTop J g U a) x = E.act (Word.atTop J g U b) x
  | .extendsGraph a b => ∀ x : A, x.val ∈ H → (E.act (Word.atTop J g U a) x).val ∈ H →
      E.act (Word.atTop J g U a) x = E.act (Word.atTop J g U b) x

include v laws₀ u

theorem correct {q : Request X} (m : q.scope ⊆ U) :
    q.test L U = true ↔ q.meaning H J gen₁ p₀ U := by
  cases q with
  | query q => exact Query.accepts L laws₀ (down_window (B:=E) gen₁ U) m
  | returns w S => exact Word.returns_iff L v laws₀ m (u S).1 (u S).2
  | same a b S => exact Word.atSupport_iff L v laws₀ (Finset.subset_union_left.trans m) (Finset.subset_union_right.trans m) (u S).1 (u S).2
  | agrees a b => exact Word.agree_iff L v laws₀ (Finset.subset_union_left.trans m) (Finset.subset_union_right.trans m)
  | extendsGraph a b => exact Word.refine_iff L v laws₀ (Finset.subset_union_left.trans m) (Finset.subset_union_right.trans m)

theorem signed {q : Request X} (m : q.scope ⊆ U) (b : Bool) :
    q.test L U = b ↔ (q.meaning H J gen₁ p₀ U ↔ b = true) := by
  rw [←correct L v laws₀ u m]
  cases q.test L U <;> cases b <;> simp

end Request

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Request.correct
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Request.signed
