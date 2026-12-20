import LogicUnity.CrossRepo.JointPinsCardinalDoubleShape

/-!
# Promotion of the order comparisons to signed diagrams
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


def Copies (P : I → Prop) :=
  ∀ {p : ℕ → ℕ} {e : ℕ → I} (v : Full.Placement p e) {F : Set I},
    First.Small F → (∀ x ∈ F, P x) → ∃ f, OrderCopy v F f

theorem doubleCopies : Copies (M:=M) Double.Short :=
  by intro p e w F b u; exact Double.Placement.copy w b u

variable (uP : Stable P) (rP : Copies P) (v : Full.Placement p e)
include uP rP v

theorem from_labels (d : Pointed A g) (a : C.Marked) (b : First.Small F)
    (u : ∀ x ∈ F, ∀ i, P (C.labels x i)) :
    ∃ f, OrderCopy v F f ∧ DiagramOn F f := by
  let X := F ∪ Set.range s
  have m : First.Small X := b.union (First.Small.nat _)
  have j : ∀ z ∈ C.support X, P z := by
    rintro _ ⟨⟨⟨x,h⟩,i⟩,rfl⟩
    rcases h with h|⟨n,rfl⟩
    · exact u x h i
    exact label uP a.natural (uP.small (Single.seed M n)) i
  obtain ⟨f,v⟩ := rP v
    (C.size.trans_lt (max_lt (First.lower M) m)) j
  have l : DiagramOn F (C.change f) := (C.signed v.mono).restrict Set.subset_union_left
  refine ⟨_,⟨fun _ h _ k => (l.order h k).mp,C.left a.natural _ v.inverse,?_,?_⟩,l⟩
  · have t : C.change f ∘ s = trim g ∘ (f ∘ s) :=
      funext fun i => C.at_seed d a v.mono (.inr (Set.mem_range_self i))
    rw [t]
    exact v.profile.trim d.strict
  intro q r u h e x k
  exact promote a.natural u h (v.along _ _ e) x (.inl k)

theorem signed (b : First.Small F) (u : ∀ x ∈ F, P x) :
    ∃ f, OrderCopy v F f ∧ DiagramOn F f := by
  obtain ⟨_,_,_,_,_,d,a⟩ := Expansion.ready M
  exact from_labels uP rP v d a b (fun x h i => label uP a.natural (u x h) i)

omit uP in
theorem copy (b : First.Small F) (d : Pointed A g) (a : C.Marked)
    (u : ∀ x ∈ F, ∀ i, P (C.labels x i)) (k : SeedHull F) :
    ∃ f : F → I, Full.Copy p e F f := by
  have j : ∀ z ∈ C.support F, P z := by
    rintro _ ⟨⟨⟨x,h⟩,i⟩,rfl⟩
    exact u x h i
  obtain ⟨f,v⟩ := rP v
    (C.size.trans_lt (max_lt (First.lower M) b)) j
  exact ⟨_,v.signed d a k⟩

theorem exact :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, P x) →
      ∃ f, OrderCopy v F f ∧ DiagramOn F f) ↔
    p = id ∨ c < δ := by
  constructor
  · intro h
    exact (Unary.exact v).mp (fun F b u => h F b (fun x m => uP.small (u x m)))
  rintro (e|e) F b u
  · exact ⟨_,Unary.identity v e F⟩
  exact signed uP rP v (b.trans_lt e) u

omit uP rP in
theorem double_iff :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) →
      ∃ f, OrderCopy v F f ∧ DiagramOn F f) ↔
    p = id ∨ c < δ := exact doubleStable doubleCopies v

end Shape
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.Copies
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.doubleCopies
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.from_labels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.double_iff
