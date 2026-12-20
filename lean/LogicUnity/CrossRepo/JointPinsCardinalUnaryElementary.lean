import LogicUnity.CrossRepo.JointPinsCardinalUnarySolution

/-!
# The exact order and elementary thresholds for unary input

The specified actions are *simultaneous* on the whole new
carrier. For elementary realization the address condition is
both necessary and sufficient. A table address also gives a
faithful free action with marks in a fixed copy of the iterate.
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

namespace Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {A : Atlas M H} {C : Atlas.Code A}
variable {X Y D Z T : Set (IterUlt M)} {w : ℕ → IterUlt M} {S : Set ℕ}
local notation "O" => AnySlot.zero M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)


open Expansion
variable (d : Ready A) (t : Pointed A g) (m : C.Natural)
variable (l : ℵ₀ ≤ c) (b : #F ≤ c) (k : c < Order.cof (Set.Iio (seed (M:=M) 1))) (u : ∀ x ∈ F, Single x)

include l b k u in
theorem pointwise : On S F c ↔ Full.Addresses M S := by
  refine ⟨fun v => addresses v.order,?_⟩
  rintro ⟨L,e,r⟩
  obtain ⟨_,_,_,_,d,t,a⟩ := Expansion.ready M
  obtain ⟨D,p,q,v,w⟩ := collect a.natural l b u
  have j : Laver (initial L) (ops L) := laver _
  obtain ⟨X,B,R,z,f,h,y,x,_⟩ := transport d t r (Full.at_zero L) j l q k v w
  exact ⟨_,X,B,R,z,p,f,h,y,x⟩

include d t m l b k u in
theorem faithful (a : Full.Entries M S) : Strong g S F c := by
  obtain ⟨L,e,r⟩ := a
  obtain ⟨D,p,q,v,w⟩ := collect m l b u
  obtain ⟨X,B,R,z,f,h,y,x,i,j⟩ := transport d t r (Full.generator L).zero
    (RealizeQiUniversality.laws L) l q k v w
  exact ⟨_,X,B,R,z,p,f,h.solution y (j (fun _ _ e => Subtype.ext e)),x,i⟩

def EverySingle (S : Set ℕ) (c : Cardinal.{u}) (P : Set ℕ → Set I → Cardinal.{u} → Prop) :=
  ∀ F : Set I, #F ≤ c → (∀ x ∈ F, Single x) → P S F c

theorem necessary (h : EverySingle (M:=M) S c Expansion.OrderOn) :
    Full.Addresses M S ∧ c < δ := by
  refine ⟨addresses (h ∅ (by simp) (by simp)),limit.{u,0} ?_⟩
  intro F b u
  obtain ⟨X,B,_,z,_,w,_⟩ := h F b u
  exact ⟨X,B,z,w⟩

include l

theorem models : EverySingle (M:=M) S c On ↔ Full.Addresses M S ∧ c < δ :=
  ⟨fun h => necessary (fun F x y => (h F x y).order),
    fun h _ x y => (pointwise l x h.2 y).mpr h.1⟩

theorem orders : EverySingle (M:=M) S c Expansion.OrderOn ↔ Full.Addresses M S ∧ c < δ :=
  ⟨necessary,fun h F x y => ((models l).mpr h F x y).order⟩

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.pointwise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.EverySingle
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.necessary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.models
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.orders
