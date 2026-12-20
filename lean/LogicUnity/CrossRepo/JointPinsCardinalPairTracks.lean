import LogicUnity.CrossRepo.JointPinsCardinalPairPull

/-!
# An arithmetic criterion for the first two literal omissions

For both the critical order and the full table-entry order, the
existence of a comparison embedding reduces to universal formulas
on the first two maps of ℕ. The formulas do not mention the
measure, its iterate, or well-foundedness over other orders.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

variable {V : Moves ℕ} {p : ℕ → ℕ} {n i j k : ℕ}
variable {f g : ℕ → IterUlt M}
local notation "R" => actual M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full

variable {B : EmbeddingAlgebra.{0,v} ℕ} {z : B.A} {e : ℕ → IterUlt M}
variable {S : Set ℕ} {c : Cardinal.{u}} {F : Set (IterUlt M)}
local notation "δ" => Order.cof (Set.Iio (s 1))

noncomputable def pair (B : EmbeddingAlgebra.{0,v} ℕ) (z : B.A) : Moves ℕ :=
  ⟨B.act (uWord B z 0),B.act (uWord B z 1),B.act_strictMono _,B.act_strictMono _⟩

theorem orbit (b : kappa B z 0 = 0) : Orbit (pair B z) (kappa B z) := by
  refine ⟨kappa_strictMono B z,b,?_,(AnySlot.indices B z (n:=1) b).fixed⟩
  intro n
  exact (AnySlot.indices B z (n:=0) b).start.next n

theorem of_tracks (h : Tracks S B z e) (a : 0 ∈ S) (b : 1 ∈ S) :
    Address M (pair B z) (kappa B z) e :=
  ⟨h.mono,h.axis,fun i => (h.keeps 0 a i).trans (congrFun (PairSlots.old_zero M) _),
    fun i => (h.keeps 1 b i).trans (congrFun (PairSlots.old_one M) _)⟩

theorem tracks (h : Address M (pair B z) (kappa B z) e) :
    Tracks {0,1} B z e := by
  refine ⟨h.mono,h.orbit,?_⟩
  intro n hn i
  rcases (show n=0 ∨ n=1 from hn) with rfl|rfl
  · exact (h.J i).trans (congrFun (PairSlots.old_zero M).symm _)
  exact (h.K i).trans (congrFun (PairSlots.old_one M).symm _)

variable (M) in
theorem tracks_iff (b : kappa B z 0 = 0) :
    (∃ e : ℕ → I, Tracks {0,1} B z e) ↔ Laws (pair B z) :=
  ⟨fun ⟨_,h⟩ => (of_tracks h (by simp) (by simp)).laws,
    fun h => (address M h (orbit b)).imp fun _ r => tracks r⟩

def Critical : Prop := ∃ L : Leveled, Laws (pair (initial L) (root L))

def Tables : Prop := ∃ L : Leveled, Laws (pair (RealizeClosedShifts.system L) (gen L))

variable (M) in
theorem addresses : Addresses M {0,1} ↔ Critical :=
  exists_congr fun L => tracks_iff M (at_zero L)

variable (M) in
theorem entries : Entries M {0,1} ↔ Tables :=
  exists_congr fun L => tracks_iff M (generator L).zero

theorem necessary (h : Addresses M S) (a : 0 ∈ S) (b : 1 ∈ S) : Critical := by
  obtain ⟨L,_,t⟩ := h
  exact ⟨L,(of_tracks t a b).laws⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.of_tracks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.tracks_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.addresses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.entries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.necessary
