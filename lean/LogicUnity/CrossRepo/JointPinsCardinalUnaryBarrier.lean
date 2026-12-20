import LogicUnity.CrossRepo.JointPinsCardinalUnaryObstruction

/-!
# The first-gap barrier on two prescribed actions

At the first gap cofinality one can already prohibit agreement
on a single family of one-slot points, even allowing arbitrary
other points and dropping all signed and elementary conditions.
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


theorem barrier (M : NormalMeasure Ω) :
    ∃ F : Set (IterUlt M), #F = Order.cof (Set.Iio (seed (M:=M) 1)) ∧
      (∀ x ∈ F, Single x) ∧
      ∀ (X : Set (IterUlt M)) (B : EmbeddingAlgebra.{u,v} X) (J K : B.A), ¬ Two F X B J K := by
  obtain ⟨A,h,k⟩ := Order.exists_cof_eq (Set.Iio (seed (M:=M) 1))
  let G := insert (seed (M:=M) 1) (Subtype.val '' A)
  let F := G ∪ (up M '' G)
  have w : ℵ₀ ≤ #A := (First.lower M).le.trans_eq k.symm
  have r : #G ≤ #A := mk_insert_le.trans (add_le_of_le w mk_image_le (one_le_aleph0.trans w))
  have b : #F ≤ #A := (mk_union_le _ _).trans (add_le_of_le w r (mk_image_le.trans r))
  have p (x) (l : x ∈ A) : x.val ∈ F := .inl (.inr ⟨x,l,rfl⟩)
  let e : A → F := fun x => ⟨_,p _ x.property⟩
  have q : Function.Injective e := fun _ _ a =>
    Subtype.ext (Subtype.ext (congrArg (fun z : F => z.val) a))
  have d : ∀ x ∈ G, Single x := by
    rintro _ (rfl|⟨x,_,rfl⟩)
    · exact Single.seed _ _
    exact old_single x.property
  refine ⟨F,(le_antisymm b (mk_le_of_injective q)).trans k,?_,?_⟩
  · rintro _ (m|⟨x,u,rfl⟩)
    · exact d _ m
    exact (Single.shift succ_strict).mpr (d x u)
  exact fun _ _ _ _ => blocks A h (.inl (.inl rfl)) p (fun x m => .inr ⟨_,m,rfl⟩)

theorem limit (h : ∀ F : Set I, #F ≤ c → (∀ x ∈ F, Single x) →
    ∃ (X : Set I) (B : EmbeddingAlgebra.{u,v} X) (z : B.A), Expansion.Bare F X B z) :
    c < δ := by
  by_contra! l
  obtain ⟨F,b,u,n⟩ := barrier.{u,v} M
  obtain ⟨_,_,_,p⟩ := h F (b.trans_le l) u
  exact n _ _ _ _ (two p)

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.barrier
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.limit
