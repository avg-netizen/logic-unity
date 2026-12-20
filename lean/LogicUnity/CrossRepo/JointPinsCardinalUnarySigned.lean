import LogicUnity.CrossRepo.JointPinsCardinalUnaryOrder

/-!
# Preserving formulas and signed rows as well as all symmetries

A natural coding uses no new slots. Thus the comparison works
for all one-slot input, and more generally for any set whose
chosen labels have this property.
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
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


variable {a b d t : IterUlt M} {k m : ℕ}

open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {A : Atlas M H} {C : Atlas.Code A}
theorem labels (v : C.Natural) (x : I) (i : ℕ) :
    slots (C.labels x i) ⊆ slots x := by
  intro n h
  by_contra k
  refine ((Expansion.absent _ _).mpr ?_) h
  have d (m) : C.labels (omitSlot M m x) i = omitSlot M m (C.labels x i) :=
    congrFun (v (skipAt_mono m) x).2 i
  rw [←d,←d,(Expansion.absent x n).mp k]

theorem single_label (v : C.Natural) (u : Single x) (i : ℕ) :
    Single (C.labels x i) :=
  fun j m k l => u j (labels v _ i m) k (labels v _ i l)

variable (w : Full.Placement p e)

theorem from_labels (d : Pointed A g) (a : C.Marked) (b : First.Small F)
    (u : ∀ x ∈ F, ∀ i, Single (C.labels x i)) :
    ∃ f, OrderCopy w F f ∧ DiagramOn F f := by
  let X := F ∪ Set.range s
  have m : First.Small X := b.union (First.Small.nat _)
  have j : ∀ z ∈ C.support X, Single z := by
    rintro _ ⟨⟨⟨x,h⟩,i⟩,rfl⟩
    rcases h with h|⟨n,rfl⟩
    · exact u x h i
    exact single_label a.natural (Single.seed M n) i
  obtain ⟨f,v⟩ := Placement.exists_copy w
    (C.size.trans_lt (max_lt (First.lower M) m)) j
  have l : DiagramOn F (C.change f) := (C.signed v.mono).restrict Set.subset_union_left
  refine ⟨_,⟨fun _ h _ k => (l.order h k).mp,C.left a.natural _ v.inverse,?_,?_⟩,l⟩
  · have t : C.change f ∘ s = trim g ∘ (f ∘ s) :=
      funext fun i => C.at_seed d a v.mono (.inr (Set.mem_range_self i))
    rw [t]
    exact v.profile.trim d.strict
  intro q r u h e x k
  exact promote a.natural u h (v.along _ _ e) x (.inl k)

theorem signed (b : First.Small F) (u : ∀ x ∈ F, Single x) :
    ∃ f, OrderCopy w F f ∧ DiagramOn F f := by
  obtain ⟨_,_,_,_,_,d,a⟩ := Expansion.ready M
  exact from_labels w d a b (fun x h i => single_label a.natural (u x h) i)

include w in
theorem copy (b : First.Small F) (d : Pointed A g) (a : C.Marked)
    (u : ∀ x ∈ F, ∀ i, Single (C.labels x i)) (k : SeedHull F) :
    ∃ f : F → I, Full.Copy p e F f := by
  have j : ∀ z ∈ C.support F, Single z := by
    rintro _ ⟨⟨⟨x,h⟩,i⟩,rfl⟩
    exact u x h i
  obtain ⟨f,v⟩ := Placement.exists_copy w
    (C.size.trans_lt (max_lt (First.lower M) b)) j
  exact ⟨_,v.signed d a k⟩

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.labels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.single_label
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.from_labels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.copy
