import LogicUnity.CrossRepo.JointPinsFullLimitStageWord

/-!
A signed test on a pair of mixed expressions.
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
variable {r : Finset X → B.A} (L : Leveled)
local notation "j₀" => root L
local notation "D₀" => initial L
open RealizeQiComparison (numeral index_numeral)
local notation "codeIndex" => RealizeQiComparison.index
variable {J : ComposeLaws B} (v : Roots B r) (law : Laver B J)
variable {U V : Finset X}
inductive Test where
  | sameArrow
  | samePoint
  | smaller

structure Query (X : Type) where
  kind : Test
  first : Word X
  second : Word X
  positive : Bool

namespace Query

def scope (q : Query X) := q.first.scope ∪ q.second.scope

def holds (J : ComposeLaws B) (r : Finset X → B.A) (q : Query X) : Prop :=
  let x := Word.value J r q.first
  let y := Word.value J r q.second
  match q.kind with
  | .sameArrow => x = y
  | .samePoint => B.crit x = B.crit y
  | .smaller => B.crit x < B.crit y

def met (J : ComposeLaws B) (r : Finset X → B.A) (q : Query X) :=
  q.holds J r ↔ q.positive = true

def compareAt (L : Leveled) (U : Finset X) (q : Query X) : Bool :=
  match q.kind with
  | .sameArrow => RealizeQiDecision.same L (q.first.emit U) (q.second.emit U)
  | .samePoint => decide (q.first.number L U = q.second.number L U)
  | .smaller => decide (q.first.number L U < q.second.number L U)

def accept (L : Leveled) (U : Finset X) (q : Query X) :=
  q.compareAt L U == q.positive

include law in
theorem correct (h : Window B r U) {q : Query X} (m : q.scope ⊆ U) :
    q.compareAt L U = true ↔ q.holds J r := by
  have m₁ : q.first.scope ⊆ U := Finset.subset_union_left.trans m
  have m₂ : q.second.scope ⊆ U := Finset.subset_union_right.trans m
  unfold compareAt holds
  cases q.kind with
  | sameArrow =>
    simp only [RealizeQiDecision.correct L (r U) law,Word.read law h m₁,Word.read law h m₂]
  | samePoint =>
    simp only [decide_eq_true_eq,Word.critical L law h m₁,Word.critical L law h m₂,
      (strict B (r U)).injective.eq_iff]
  | smaller =>
    simp only [decide_eq_true_eq,Word.critical L law h m₁,Word.critical L law h m₂,
      (strict B (r U)).lt_iff_lt]

include law in
theorem accepts (h : Window B r U) {q : Query X} (m : q.scope ⊆ U) :
    q.accept L U = true ↔ q.met J r := by
  rw [accept,beq_iff_eq,met,←correct L law h m]
  cases q.compareAt L U <;> cases q.positive <;> simp

end Query

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Query.correct
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Query.accepts
