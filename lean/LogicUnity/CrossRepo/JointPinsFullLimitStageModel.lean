import LogicUnity.CrossRepo.JointPinsFullLimitStageEmbedding

/-!
The critical limit has no unnamed points or arrows.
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
variable {F G K : Finset X} {j m : ℕ}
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
variable {β : Type u₂} [LinearOrder β] [WellFoundedLT β] {B' : EmbeddingAlgebra.{u₂,u₃} β}
variable {J' : ComposeLaws B'} {r' : Finset X → B'.A}
variable (v' : Roots B' r') (law' : Laver B' J')
variable {h : B.A → B'.A} {k : α → β}
local notation "P₀" => Position (D:=D₀) j₀
local notation "A₀" => Arrow (D:=D₀) j₀
local notation "f₀" => factor (D:=D₀) j₀
theorem through_factor [WellFoundedLT (Position z X)] (F : Finset X) (c : Code) :
    eval (composition X z l) (factor z F) c = (arrows z X).put F (eval C z c) := by
  induction c with
  | gen => rfl
  | app a b ha hb =>
    rw [eval,ha,hb]
    exact app_put z F _ _
  | comp a b ha hb =>
    rw [eval,ha,hb]
    exact comp_put z l F _ _

theorem base_laws : Laver D₀ (ops L) := RealizeLaverLists.laver _

noncomputable abbrev calculus (X : Type) [LinearOrder X] [WellFoundedLT (P₀ X)] :=
  composition X (D:=D₀) j₀ (base_laws L)

variable [WellFoundedLT (Position (D:=initial L) (root L) X)]

theorem calculus_laws :
    Laver (algebra X (D:=D₀) j₀) (calculus L X) := laver X (D:=D₀) j₀ (base_laws L)

theorem read_stage (F : Finset X) (c : Code) :
    Word.value (calculus L X) f₀ (.atSet F c) =
      (arrows (D:=D₀) j₀ X).put F (build L c) := through_factor (D:=D₀) j₀ (base_laws L) F _

theorem level_stage (F : Finset X) (n : ℕ) :
    (algebra X (D:=D₀) j₀).crit (Word.value (calculus L X) f₀ (.atSet F (numeral n))) =
      (levels (D:=D₀) j₀ X).put F n := by
  rw [read_stage]
  exact (crit_put (D:=D₀) j₀ F _).trans (congrArg ((levels (D:=D₀) j₀ X).put F)
    ((RealizeQiUniversality.computes_initial L _).trans (index_numeral L _)))

theorem generated : Generated (calculus L X) f₀ where
  arrows := by
    intro a
    obtain ⟨F,p,rfl⟩ := (arrows (D:=D₀) j₀ X).full a
    obtain ⟨c,rfl⟩ := RealizeQiUniversality.generated L p
    exact ⟨_,read_stage L F c⟩
  points := by
    intro x
    obtain ⟨F,n,rfl⟩ := (levels (D:=D₀) j₀ X).full x
    exact ⟨_,level_stage L F n⟩

include v law in
theorem unique_map :
    ∃! fg : (A₀ X → B.A) × (P₀ X → α), Agrees (calculus L X) f₀ J r fg.1 fg.2 :=
  initiality L (factors _) (calculus_laws L) v law (generated L)

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.through_factor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.base_laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.calculus_laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.read_stage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.level_stage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.generated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.unique_map
