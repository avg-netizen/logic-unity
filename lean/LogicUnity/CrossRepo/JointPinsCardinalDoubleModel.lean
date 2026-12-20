import LogicUnity.CrossRepo.JointPinsCardinalDoubleTransport

/-!
# General threshold from all order copies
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

namespace Shape
open Unary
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


variable {P : IterUlt M → Prop}


open Expansion
variable (d : Ready A) (t : Pointed A g) (m : C.Natural)
variable (uP : Stable P) (rP : Copies P)
variable (l : ℵ₀ ≤ c) (b : #F ≤ c) (k : c < Order.cof (Set.Iio (seed (M:=M) 1)))
variable (u : ∀ x ∈ F, P x)

include uP rP l b k u in
theorem pointwise : Unary.On S F c ↔ Full.Addresses M S := by
  refine ⟨fun v => Unary.addresses v.order,?_⟩
  rintro ⟨L,e,r⟩
  obtain ⟨_,_,_,_,d,t,a⟩ := Expansion.ready M
  obtain ⟨D,p,q,v,w⟩ := collect uP a.natural l b u
  have j : Laver (initial L) (ops L) := laver _
  obtain ⟨X,B,R,z,f,h,y,x,_⟩ := transport d t r (Full.at_zero L) j l q v
    (rP _ (q.trans_lt k) w)
  exact ⟨_,X,B,R,z,p,f,h,y,x⟩

include d t m uP rP l b k u in
theorem faithful (a : Full.Entries M S) : Strong g S F c := by
  obtain ⟨L,e,r⟩ := a
  obtain ⟨D,p,q,v,w⟩ := collect uP m l b u
  obtain ⟨X,B,R,z,f,h,y,x,i,j⟩ := transport d t r (Full.generator L).zero
    (RealizeQiUniversality.laws L) l q v (rP _ (q.trans_lt k) w)
  exact ⟨_,X,B,R,z,p,f,h.solution y (j (fun _ _ e => Subtype.ext e)),x,i⟩

def Every (P : I → Prop) (S : Set ℕ) (c : Cardinal.{u})
    (R : Set ℕ → Set I → Cardinal.{u} → Prop) :=
  ∀ F : Set I, #F ≤ c → (∀ x ∈ F, P x) → R S F c

include uP rP l

theorem models : Every P S c Unary.On ↔ Full.Addresses M S ∧ c < δ :=
  ⟨fun v => (Unary.models l).mp (fun F x y => v F x (fun z h => uP.small (y z h))),
    fun h _ x y => (pointwise uP rP l x h.2 y).mpr h.1⟩

theorem orders : Every P S c Expansion.OrderOn ↔ Full.Addresses M S ∧ c < δ :=
  ⟨fun v => (Unary.orders l).mp (fun F x y => v F x (fun z h => uP.small (y z h))),
    fun h F x y => ((models uP rP l).mpr h F x y).order⟩

include d t m in
theorem complete : Every P Set.univ c (Strong g) ↔ Full.Limit.Critical ∧ c < δ :=
  ⟨fun v => (Unary.total l).mp (fun F x y =>
    (v F x (fun z h => uP.small (y z h))).on),
    fun h _ x y => faithful d t m uP rP l x h.2 y
      ((Full.Limit.entries M).mpr (Full.Limit.critical_tables.mp h.1))⟩

end Shape
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.pointwise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.Every
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.models
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.orders
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.complete
