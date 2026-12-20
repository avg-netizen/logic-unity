import LogicUnity.CrossRepo.JointPinsFullLimitSufficient

/-!
# The measure-independent tests for full agreement

Given a normal measure, agreement with all omissions on the entire
carrier is characterized by well-founded finite comparisons on
countable orders for the critical indices. The corresponding test
on table entries yields a faithful instance.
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
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
    {a b c : Ω} {F G : Finset Ω} {x y : State Ω}
open RealizeQiUniversality (initial root ops build)


theorem criterion (M : NormalMeasure Ω) (b : Blocks (kappa D z)) :
    (∃ e : ℕ → IterUlt M, Tracks Set.univ D z e) ↔ CountableTest z :=
  ⟨by rintro ⟨_,h⟩; exact (countable_iff _).mpr (necessary h),
    fun w => sufficient b M (from_countable _ w Ω)⟩

theorem measured_test (M : NormalMeasure Ω) (b : Blocks (kappa D z)) :
    WellFounded (Less (X:=Ω) z) ↔ CountableTest z := by
  refine ⟨fun w => (criterion M b).mp (sufficient b M w),fun h => from_countable _ h _⟩

def Critical := ∃ L : Leveled, CountableTest (D:=initial L) (root L)
def Tables := ∃ L : Leveled, CountableTest (D:=system L) (gen L)

theorem critical_base (L : Leveled) : Blocks (kappa (initial L) (root L)) :=
  ⟨kappa_strictMono _ _,at_zero L⟩

theorem addresses (M : NormalMeasure Ω) : Addresses M Set.univ ↔ Critical :=
  exists_congr fun L => criterion M (critical_base L)

theorem entries (M : NormalMeasure Ω) : Entries M Set.univ ↔ Tables :=
  exists_congr fun L => criterion M (generator L)

theorem total (t : Critical) : FTotal := by
  obtain ⟨L,_⟩ := t
  exact omega_forces (initial L) (root L)

variable {T : Set (IterUlt M)} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ) (size : #T ≤ κ) (m : κ ≤ #Ω)
include l size m

theorem exact : NativeOn Set.univ T κ ↔ Critical :=
  (Full.criterion l size m).symm.trans (addresses M)

theorem faithful (w : Tables) : FaithfulOn Set.univ T κ :=
  Entries.faithful l size m ((entries M).mpr w)

theorem necessary_faithful (w : FaithfulOn Set.univ T κ) : Critical :=
  (exact l size m).mp w.native

omit l size m in
theorem different_measures {Ω' : Type v} [LinearOrder Ω'] [WellFoundedLT Ω']
    (M : NormalMeasure Ω) (N : NormalMeasure Ω') :
    Addresses M Set.univ ↔ Addresses N Set.univ :=
  (addresses M).trans (addresses N).symm

theorem transfer {Ω' : Type v} [LinearOrder Ω'] [WellFoundedLT Ω']
    {N : NormalMeasure Ω'} {T' : Set (IterUlt N)} {κ' : Cardinal.{v}}
    (h : ℵ₀ ≤ κ') (t : #T' ≤ κ') (r : κ' ≤ #Ω') :
    NativeOn Set.univ T κ ↔ NativeOn Set.univ T' κ' :=
  (exact l size m).trans (exact h t r).symm

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.measured_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.addresses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.entries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.necessary_faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.different_measures
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.transfer
