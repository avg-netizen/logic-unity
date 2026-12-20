import LogicUnity.CrossRepo.JointPinsFullLimitStageModel
import LogicUnity.CrossRepo.JointPinsFullInclusion

/-!
Reading mixed-stage words on the original hull with a fixed top.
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
namespace Word

def certificate (L : Leveled) (U : Finset X) (w : Word X) :=
  record (level L (emit U w)) (emit U w)

def returns (L : Leveled) (U : Finset X) (w : Word X) (S : Finset ℕ) :=
  (certificate L U w).allows (S.sort (· ≤ ·))

def atSupport (L : Leveled) (U : Finset X) (w₁ w₂ : Word X) (S : Finset ℕ) :=
  (S.sort (· ≤ ·)).all fun i =>
    output (level L (emit U w₁)) (emit U w₁) i == output (level L (emit U w₂)) (emit U w₂) i

def agree (L : Leveled) (U : Finset X) (w₁ w₂ : Word X) :=
  RealizeRestriction.same (level L (emit U w₁)) (emit U w₁)
    (level L (emit U w₂)) (emit U w₂)

noncomputable def atTop (J : ComposeLaws E) (g : E.A) (U : Finset X) :=
  Word.value J (down (B:=E) g U)

include laws₀ in
theorem atTop_eq (m : w₁.scope ⊆ U) :
    atTop J gen₁ U w₁ = eval J gen₁ (emit U w₁) := by
  have h := read laws₀ (down_window (B:=E) gen₁ U) m
  rw [down_top] at h
  exact h.symm

include v laws₀

theorem returns_iff (m : w₁.scope ⊆ U) (u : input.val ∈ H) (a : slots input.val = S) :
    returns L U w₁ S = true ↔ (E.act (atTop J gen₁ U w₁) input).val ∈ H := by
  rw [atTop_eq laws₀ m]
  exact v.by_slots laws₀ (solution L _) u _ ((Finset.sort_toFinset ..).trans a.symm)

theorem atSupport_iff (m : w₁.scope ⊆ U) (n : w₂.scope ⊆ U)
    (u : input.val ∈ H) (a : slots input.val = S) :
    atSupport L U w₁ w₂ S = true ↔
      E.act (atTop J gen₁ U w₁) input = E.act (atTop J gen₁ U w₂) input := by
  rw [atTop_eq laws₀ m,atTop_eq laws₀ n,v.outputs laws₀ L _ _ u,a]
  simp only [atSupport,List.all_eq_true,Finset.mem_sort,beq_iff_eq]

theorem agree_iff (m : w₁.scope ⊆ U) (n : w₂.scope ⊆ U) :
    agree L U w₁ w₂ = true ↔ ∀ x : A, x.val ∈ H →
      E.act (atTop J gen₁ U w₁) x = E.act (atTop J gen₁ U w₂) x := by
  rw [atTop_eq laws₀ m,atTop_eq laws₀ n]
  exact v.same_on_hull laws₀ L _ _

theorem refine_iff (m : w₁.scope ⊆ U) (n : w₂.scope ⊆ U) :
    (certificate L U w₁).refines (certificate L U w₂) = true ↔ ∀ x : A, x.val ∈ H →
      (E.act (atTop J gen₁ U w₁) x).val ∈ H →
      E.act (atTop J gen₁ U w₁) x = E.act (atTop J gen₁ U w₂) x := by
  rw [atTop_eq laws₀ m,atTop_eq laws₀ n]
  exact v.extends_graph laws₀ (solution L _) (solution L _)

end Word

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.atTop_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.returns_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.atSupport_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.agree_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.refine_iff
