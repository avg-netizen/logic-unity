import LogicUnity.CrossRepo.JointPinsCardinalDoubleCopy

/-!
# A general transfer for constraints on the active positions

A constraint stable under renaming, pullback and deletion of
positions permits the same elementary-carrier constructions as
for a unary input. Only the order copies remain to be supplied.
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


structure Stable (P : I → Prop) : Prop where
  small : ∀ {x}, Single x → P x
  maps : ∀ {p : ℕ → ℕ} (a : StrictMono p) {x}, P (shift M _ a x) ↔ P x
  sub : ∀ {x y : I}, slots y ⊆ slots x → P x → P y

theorem doubleStable : Stable (M:=M) Double.Short :=
  ⟨fun h => Double.short h,fun a => Double.Short.shift a,
    fun h k => (Finset.card_le_card h).trans k⟩

theorem label (m : Stable P) (v : C.Natural) (u : P x) (i : ℕ) : P (C.labels x i) :=
  m.sub (labels v x i) u

theorem successor (m : Stable P) (h : P x) : P (Unary.succ x) := by
  have v : slots (Unary.succ x) ⊆ slots x := by
    intro i a
    by_contra k
    refine ((Expansion.absent _ _).mpr ?_) a
    exact (succ_shift (skipAt_mono (i+1)) x).trans
      ((congrArg Unary.succ ((Expansion.absent _ i).mp k)).trans (succ_shift (skipAt_mono i) x).symm)
  exact m.sub v h

theorem fill (w : Stable P) (l : ℵ₀ ≤ c) (b : #F ≤ c) (u : ∀ x ∈ F, P x) :
    ∃ D : Set I, F ⊆ D ∧ #D ≤ c ∧ Filled D ∧ ∀ x ∈ D, P x := by
  let op : ULift.{u} (ℕ ⊕ List ℕ) ⊕ ULift.{u} (List ℕ) ⊕ ULift.{u} Unit →
      List I → List I → List I → List I :=
    Sum.elim (seedOp M) (Sum.elim (fun w L _ _ => L.map (PairSlots.retract M w.down))
      (fun _ L _ _ => L.map Unary.succ))
  have t : #(insert O F : Set I) ≤ c := mk_insert_le.trans (add_le_of_le l b (one_le_aleph0.trans l))
  obtain ⟨G,e,m,k⟩ := small_hull l (mk_le_aleph0.trans l) op t
  let D := {x ∈ G | P x}
  refine ⟨D,fun _ h => ⟨e (.inr h),u _ h⟩,
    (mk_le_mk_of_subset (show D ⊆ G from fun _ h => h.1)).trans m,
    ⟨⟨?_,?_,?_⟩,⟨e (.inl rfl),w.small (Single.old (AnySlot.below M 0))⟩,?_⟩,fun _ h => h.2⟩
  · intro n
    exact ⟨k (.inl ⟨.inl n⟩) [] [] [] (by simp) (by simp) (by simp) _ List.mem_cons_self,
      w.small (Single.seed _ _)⟩
  · intro p a x h
    refine ⟨?_,(w.maps a).mpr h.2⟩
    apply k (.inl ⟨.inr (Blocks.word x p)⟩) [x] [] [] (by simpa using h.1) (by simp) (by simp)
    simp [op,seedOp,Blocks.read_shift x a]
  · intro p a x h
    refine ⟨?_,(w.maps a).mp h.2⟩
    apply k (.inr (.inl ⟨Blocks.word x p⟩)) [shift M _ a x] [] []
      (by simpa using h.1) (by simp) (by simp)
    simp [op,PairSlots.retract_word x a]
  intro x h
  exact ⟨k (.inr (.inr ⟨()⟩)) [x] [] [] (by simpa using h.1) (by simp) (by simp)
    _ List.mem_cons_self,successor w h.2⟩

end Shape
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.Stable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.doubleStable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.label
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.successor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.fill
