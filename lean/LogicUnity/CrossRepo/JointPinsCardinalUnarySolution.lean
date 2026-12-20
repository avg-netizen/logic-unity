import LogicUnity.CrossRepo.JointPinsCardinalUnaryBarrier

/-!
# Signed models and their faithful free versions

The difference from a full pattern is confined to the old
carrier's closure under the particular native witnesses. In
particular right and left tests are exact, including on terms
whose supports involve several different labels.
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


variable {B₀ : EmbeddingAlgebra.{u,v} X} {z₀ : B₀.A} {L : ComposeLaws B₀}

structure Solution (D X : Set I) (B : EmbeddingAlgebra X) (L : ComposeLaws B) (z : B.A) :
    Prop extends Model D X B z where
  laver : Laver B L
  inj : Function.Injective B.act
  free : ∀ a b, B.act (term B z a) = B.act (term B z b) ↔ LDEq a b

theorem Model.solution (v : Model D X B₀ z₀) (l : Laver B₀ L) (j : Function.Injective B₀.act) :
    Solution D X B₀ L z₀ := by
  have p := Full.from_local B₀ z₀ (fun y => (v.bounded y).subset (fun _ h =>
    ⟨(Set.range_comp_subset_range ..) h.1,h.2⟩))
  exact ⟨v,l,j,fun a b => j.eq_iff.trans (free B₀ z₀ (leveled_of_F p) a b)⟩

theorem Solution.restrict (v : Solution D X B₀ L z₀) (b : T ⊆ D) (l : PairSlots.Reflect T) :
    Full.Solution T X B₀ L z₀ :=
  ⟨v.toModel.restrict b l L,v.laver,v.inj,v.free⟩

def On (S : Set ℕ) (T : Set I) (c : Cardinal.{u}) :=
  ∃ (D X : Set I) (B : EmbeddingAlgebra.{u,0} X) (L : ComposeLaws B) (z : B.A),
    T ⊆ D ∧ #X ≤ c ∧ Model D X B z ∧ Laver B L ∧ Full.Matches S X B z

def Strong (g : Ω → Ω) (S : Set ℕ) (T : Set I) (c : Cardinal.{u}) :=
  ∃ (D X : Set I) (B : EmbeddingAlgebra.{u,0} X) (L : ComposeLaws B) (z : B.A),
    T ⊆ D ∧ #X ≤ c ∧ Solution D X B L z ∧ Full.Matches S X B z ∧ Expansion.Marks g B

theorem Strong.on (v : Strong g S T c) : On S T c := by
  obtain ⟨D,X,B,L,z,k,b,m,h,_⟩ := v
  exact ⟨D,X,B,L,z,k,b,m.toModel,m.laver,h⟩

theorem On.order (v : On S T c) : Expansion.OrderOn S T c := by
  obtain ⟨_,X,B,L,z,k,b,m,l,h⟩ := v
  exact ⟨X,B,L,z,b,⟨k.trans m.subset,m.axis,fun n x y => m.moves n x (k y),
    fun a x y r => m.back a x (k y) (k r),fun a d x y => m.compare a d x (k y),m.bounded⟩,l,h⟩

theorem addresses (v : Expansion.OrderOn S T c) : Full.Addresses M S := by
  obtain ⟨_,_,_,_,_,m,_,h⟩ := v
  exact Full.Tracks.addresses h (fun y => (m.bounded y).subset (fun _ l =>
    ⟨(Set.range_comp_subset_range ..) l.1,l.2⟩))

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Solution
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Model.solution
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Solution.restrict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.On
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Strong
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Strong.on
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.On.order
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.addresses
