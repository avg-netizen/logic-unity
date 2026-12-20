import LogicUnity.CrossRepo.JointPinsCardinalDoubleSigned

/-!
# Joint transfer with a prescribed action and an arbitrary order copy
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
variable {B₀ : EmbeddingAlgebra.{0,v} ℕ} {z₀ : B₀.A} {L : ComposeLaws B₀}
variable (d : Ready A) (t : Pointed A g)

include d t in
theorem transport (h : Full.Tracks S B₀ z₀ e) (j : kappa B₀ z₀ 0 = 0) (a : Laver B₀ L)
    (l : ℵ₀ ≤ c) (b : #D ≤ c) (v : Filled D)
    (u : ∃ f, OrderCopy (h.place j) D f) :
    ∃ (X : Set I) (B : EmbeddingAlgebra.{u,v} X) (R : ComposeLaws B) (z : B.A),
      #X ≤ c ∧ Model (hull A D) X B z ∧ Laver B R ∧ Full.Matches S X B z ∧
      Marks g B ∧ (Function.Injective B₀.act → Function.Injective B.act) := by
  obtain ⟨f,m⟩ := u
  have w := Chart.display v.toDomain h j m
  have r := Chart.matched v.toDomain h j m
  let Q := v.toDomain.algebra (Chart.iso m) B₀
  let T := v.toDomain.composition (Chart.iso m) B₀ L
  refine ⟨hull A (f '' D),Expansion.algebra w.basis t Q,operation w.basis t Q T,z₀,
    Expansion.count l ((le_aleph0_iff_set_countable.mpr d.countable).trans l)
      (mk_image_le.trans b),
    w.model v t d,Expansion.laws _ _ _ (v.toDomain.laws _ _ a),w.toBare.tracks t r,?_,?_⟩
  · exact fun x => ⟨(Q.crit x).val,rfl⟩
  exact fun i => inj w.basis t Q (v.toDomain.injective _ _ i)

theorem collect (uP : Stable P) (m : C.Natural) (l : ℵ₀ ≤ c) (b : #F ≤ c) (u : ∀ x ∈ F, P x) :
    ∃ D : Set I, F ⊆ hull A D ∧ #D ≤ c ∧ Filled D ∧ ∀ x ∈ D, P x := by
  have h : ∀ x ∈ C.support F, P x := by
    rintro _ ⟨⟨⟨x,k⟩,i⟩,rfl⟩
    exact label uP m (u x k) i
  obtain ⟨D,p,q,r,a⟩ := fill uP l (C.size.trans (max_le l b)) h
  exact ⟨D,fun x w => ⟨C.labels x,⟨C.mono _,fun i => p ⟨⟨⟨_,w⟩,i⟩,rfl⟩⟩,C.term x,C.back x⟩,
    q,r,a⟩

end Shape
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.transport
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Shape.collect
