import LogicUnity.CrossRepo.JointPinsFullLimitStageFactors

/-!
An intrinsic criterion using only the generators for the finite sets.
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
variable {C : ComposeLaws D} (l : Laver D C)
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {α : Type u₀} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra.{u₀,u₁} α}
variable {r : Finset X → B.A} (L : Leveled)
local notation "j₀" => root L
local notation "D₀" => initial L
/-- A single well-ordered model, with cofinal dyadic critical points
for the generator indexed by the empty set. -/
def Rooted (X : Type) [LinearOrder X] :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (r : Finset X → B.A),
    Roots B r ∧ ∀ x, ∃ i, x < gamma B (r ∅) i

theorem Rooted.leveled (h : Rooted X) : Leveled := by
  obtain ⟨α,l,w,B,r,_,q⟩ := h
  exact (le_iff B (r ∅)).mpr (fun _ => q _)

theorem Rooted.test (h : Rooted X) :
    WellFounded (Less (D:=D₀) j₀ (X:=X)) := by
  obtain ⟨α,l,w,B,r,v,_⟩ := h
  exact v.wellFounded L

theorem of_wellFounded {D : EmbeddingAlgebra.{0,0} ℕ} (z : D.A)
    (h : WellFounded (Less z (X:=X))) : Rooted X := by
  letI := (precise (X:=X) z).mpr h
  exact ⟨Position z X,inferInstance,inferInstance,algebra X z,factor z,factors z,
    factor_cofinal z ∅⟩

theorem rooted_iff : Rooted X ↔
    ∃ L : Leveled, WellFounded (Less (D:=initial L) (root L) (X:=X)) := by
  refine ⟨fun h => ⟨h.leveled,h.test _⟩,?_⟩
  rintro ⟨L,h⟩
  exact of_wellFounded _ h

def AllRoots : Prop := ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], Rooted X

theorem critical_iff : Critical ↔ AllRoots := by
  constructor
  · rintro ⟨L,u⟩ X _ _
    exact of_wellFounded _ (from_countable _ u X)
  intro h
  exact ⟨(h ℕ).leveled,fun X _ _ _ => (h X).test _⟩

theorem countable_roots : AllRoots ↔
    ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X], Rooted X := by
  refine ⟨fun h X _ _ _ => h X,fun h => critical_iff.mp ?_⟩
  exact ⟨(h ℕ).leveled,fun X _ _ _ => (h X).test _⟩

theorem native_roots {T : Set (IterUlt M)} {κ : Cardinal.{u}} (b : ℵ₀ ≤ κ) (size : #T ≤ κ)
    (cap : κ ≤ #Ω) : NativeOn Set.univ T κ ↔ AllRoots :=
  (Limit.exact b size cap).trans critical_iff

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Rooted.leveled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Rooted.test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.of_wellFounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.rooted_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.countable_roots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.native_roots
