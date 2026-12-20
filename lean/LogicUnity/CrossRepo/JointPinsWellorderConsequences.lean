import LogicUnity.CrossRepo.JointPinsWellorderComparison
import LogicUnity.CrossRepo.JointPinsFullLimitDilator

/-!
# Consequences of the comparison

The two types of omissions have equivalent dilator realizability.
The existence test with full agreement on a measured carrier is
unchanged by requiring a faithful action. The same hypothesis also
gives unrestricted Laver–Steel in every generated root model.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables RealizeClosedShifts RealizeLaverLists RealizeQiSource
open RealizeQiUniversality (initial root)
open Cardinal

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
variable {T : Set (IterUlt M)} {κ : Cardinal.{u}}

theorem same_dilators (L : Leveled) :
    Realizable (D:=initial L) (root L) ↔ Realizable (D:=system L) (gen L) :=
  (levels_iff L).trans ((levels_steel L).trans (steel_iff L).symm)

theorem same_preservation (L : Leveled) :
    Preserves (D:=initial L) (root L) ↔ Preserves (D:=system L) (gen L) :=
  (preserves_iff _).trans ((same_dilators L).trans (preserves_iff _).symm)

theorem same_placements (M : NormalMeasure Ω) :
    Addresses M Set.univ ↔ Entries M Set.univ :=
  (addresses M).trans (critical_tables.trans (entries M).symm)

variable (l : ℵ₀ ≤ κ) (size : #T ≤ κ) (m : κ ≤ #Ω)
include l size m

theorem faithful_exact : FaithfulOn Set.univ T κ ↔ Critical :=
  ⟨necessary_faithful l size m,fun h => faithful l size m (critical_tables.mp h)⟩

theorem native_faithful : NativeOn Set.univ T κ ↔ FaithfulOn Set.univ T κ :=
  (Limit.exact l size m).trans (faithful_exact l size m).symm

theorem faithful_transfer {Ω' : Type v} [LinearOrder Ω'] [WellFoundedLT Ω']
    {N : NormalMeasure Ω'} {T' : Set (IterUlt N)} {κ' : Cardinal.{v}}
    (h : ℵ₀ ≤ κ') (t : #T' ≤ κ') (r : κ' ≤ #Ω') :
    FaithfulOn Set.univ T κ ↔ FaithfulOn Set.univ T' κ' :=
  (faithful_exact l size m).trans (faithful_exact h t r).symm

omit l size m

namespace Stages

variable {X : Type} [LinearOrder X] [WellFoundedLT X]
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra α} {r : Finset X → B.A}
variable {J : ComposeLaws B}

theorem generated_steel (h : Critical)
    (v : Roots B r) (law : Laver B J) (g : Generated J r) : SteelProducts B := by
  obtain ⟨L,w⟩ := critical_tables.mp h
  exact (entries_iff_products L v law g).mp (from_countable _ w X)

theorem generated_cofinal_products (h : Critical)
    (v : Roots B r) (law : Laver B J) (g : Generated J r)
    (f : ℕ → B.A) (step : ∀ n, ∃ a, f (n+1) = B.app (f n) a) :
    ∀ b, ∃ n, b ≤ B.crit (f n) :=
  (products_iff_cofinal.mp (generated_steel h v law g)) f step

theorem rooted_chains (h : Critical) (v : Roots B r)
    (cof : ∀ x, ∃ i, x < gamma B (r ∅) i) : RootChains B r := by
  obtain ⟨L,w⟩ := critical_tables.mp h
  exact (entries_iff_chains L v cof).mp (from_countable _ w X)

end Stages

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.same_dilators
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.same_preservation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.same_placements
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.faithful_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.native_faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.faithful_transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.generated_steel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.generated_cofinal_products
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.rooted_chains
