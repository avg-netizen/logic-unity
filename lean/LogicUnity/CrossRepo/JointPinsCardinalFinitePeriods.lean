import LogicUnity.CrossRepo.JointPinsCardinalFiniteWindow

/-!
# The exact finite-table condition for arbitrary finite sets

The comparison of the periods of two adjacent words at every
finite level suffices for the entire initial segment through the
higher word. Neither that comparison nor totality is assumed
without an explicit hypothesis.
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

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

variable {e : ℕ → IterUlt M} {S : Set ℕ}

open Proofs.III25 AppMovingHighKey
variable {c : Cardinal.{u}} {Y : Set (IterUlt M)}
local notation "δ" => Order.cof (Set.Iio (s 1))

def Periods (i : ℕ) : Prop :=
  ∀ n p q, FirstHit (2^n) (evalL n (uL i)) p →
    FirstHit (2^n) (evalL n (uL (i+1))) q → p ≤ q

theorem first : Periods 0 ↔ GenPeriods := Iff.rfl

theorem later (i : ℕ) : Periods (i+2) ↔ LaverUChain.UChainAt i := Iff.rfl

theorem square_iff (L : Leveled) (i : ℕ) :
    Square (D:=initial L) (root L) i ↔ Periods i := by
  have h := action_le_iff_periods L (uL i) (uL (i+1))
  rw [Square]
  simp only [Full.Limit.step,Full.moves_nat]
  exact h

theorem Periods.down (t : FTotal) (q : Periods j) (l : i ≤ j) : Periods i :=
  (square_iff (leveled_of_F t) i).mp (((square_iff _ j).mpr q).down l)

variable (M) in
theorem addresses (u : Upper S j) : Full.Addresses M S ↔ FTotal ∧ Periods j := by
  constructor
  · rintro ⟨L,e,h⟩
    exact ⟨omega_forces (initial L) (root L),(square_iff L j).mp (u.square h)⟩
  rintro ⟨t,q⟩
  let L := leveled_of_F t
  exact ⟨L,(tracks M u (critical_base L)).mpr ((square_iff L _).mpr q)⟩

def SlotSquare (i : ℕ) : Prop :=
  ∃ L : Leveled, Square (D:=RealizeClosedShifts.system L) (gen L) i

variable (M) in
theorem entries (u : Upper S j) : Full.Entries M S ↔ SlotSquare j :=
  exists_congr fun L => tracks M u (Full.generator L)

theorem required_period (a : i ∈ S) (b : j+1 ∈ S) (l : i ≤ j)
    (h : Full.Addresses M S) : FTotal ∧ Periods j := by
  obtain ⟨L,e,h⟩ := h
  exact ⟨omega_forces (initial L) (root L),(square_iff L _).mp (required h a b l)⟩

theorem native (u : Upper S j) (l : ℵ₀ ≤ c) (d : #Y ≤ c) (h : c < selectorSize M) :
    NativeOn S Y c ↔ FTotal ∧ Periods j :=
  (Native.criterion l d h).symm.trans (addresses M u)

theorem faithful (u : Upper S j) (l : ℵ₀ ≤ c) (d : #Y ≤ c) (h : c < selectorSize M)
    (q : SlotSquare j) : FaithfulOn S Y c :=
  Native.faithful l d h ((entries M u).mpr q)

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.square_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Periods.down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.addresses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.entries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.required_period
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.faithful
