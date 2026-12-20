import LogicUnity.CrossRepo.JointPinsFullLimitStageInsert
import LogicUnity.CrossRepo.JointPinsFullLimitStageDescend

/-!
Pointwise compatibility implies compatibility at every finite stage

The index of insertion depends only on the original finite sites, so
all arguments use exactly the same jump.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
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
namespace Insertion
variable (s : Insertion P) {t : Finset X × P}
variable (r : Insertion Q) (b : Insertion R)

theorem action_eq (F G : Finset X) (x : P) (a : X) :
    (s.diagram X).send F (insert a G) x =
    if a ∈ G ∪ F then (s.diagram X).send F G x
    else s.jump (pos (G ∪ F) a) ((s.diagram X).send F G x) := by
  change (s.grow (insert a G) (F,x)).2 = _
  rw [s.insert_any,Insertion.add,s.support]
  split <;> rfl

theorem unary (f : P → Q) (h : ∀ i a, f (s.jump i a) = r.jump i (f a))
    (F G : Finset X) (x : P) :
    (r.diagram X).send F G (f x) = f ((s.diagram X).send F G x) := by
  induction G using Finset.induction_on with
  | empty => simp [diagram]
  | insert a G _ ih =>
    rw [s.action_eq,r.action_eq,ih]
    split
    · rfl
    exact (h _ _).symm

theorem binary (f : P → Q → R)
    (h : ∀ i x y, f (s.jump i x) (r.jump i y) = b.jump i (f x y))
    (F G : Finset X) (x : P) (y : Q) :
    (b.diagram X).send F G (f x y) =
      f ((s.diagram X).send F G x) ((r.diagram X).send F G y) := by
  induction G using Finset.induction_on with
  | empty => simp [diagram]
  | insert a G _ ih =>
    rw [s.action_eq,r.action_eq,b.action_eq,ih]
    split
    · rfl
    exact (h _ _ _).symm

theorem cancel (h : ∀ i, Function.Injective (s.jump i)) : (s.diagram X).Cancel := by
  suffices ∀ F G : Finset X, Function.Injective ((s.diagram X).send F G) from
    fun F G _ => this _ _
  intro F G
  induction G using Finset.induction_on with
  | empty =>
    intro a c u
    simpa [diagram] using u
  | insert a G _ ih =>
    intro x y u
    rw [s.action_eq,s.action_eq] at u
    split at u
    · exact ih u
    exact ih (h _ u)

theorem unary_compatible (X : Type) [LinearOrder X] (f : P → Q)
    (h : ∀ i a, f (s.jump i a) = r.jump i (f a)) :
    (s.diagram X).Unary (fun F x => (r.diagram X).put F (f x)) := by
  intro F G l a
  dsimp only
  rw [←s.unary r f h]
  exact (r.diagram X).move l _

theorem binary_compatible (X : Type) [LinearOrder X] (f : P → Q → R)
    (h : ∀ i x y, f (s.jump i x) (r.jump i y) = b.jump i (f x y)) :
    (s.diagram X).Compatible (r.diagram X) (fun F x y => (b.diagram X).put F (f x y)) := by
  intro F G l x y
  dsimp only
  rw [←s.binary r b f h]
  exact (b.diagram X).move l _

end Insertion

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.action_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.unary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.binary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.cancel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.unary_compatible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.binary_compatible
