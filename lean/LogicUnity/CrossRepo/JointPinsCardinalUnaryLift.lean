import LogicUnity.CrossRepo.JointPinsCardinalUnaryDisplay

/-!
# Lifting both tests to every term in the old carrier

The old carrier is the hull of the old labels. The only
dependencies that need to return to the old domain are those
of the essential labels, even if some unused ones move elsewhere.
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


namespace Display
open Expansion
variable {B₀ : EmbeddingAlgebra.{u,v} X} {z₀ : B₀.A}
variable (v : Display D X B₀ z₀) (l : Filled D) (t : Pointed A g)
local notation "Y₀" => hull A X
local notation "Z₀" => hull A D
local notation "U" => Expansion.algebra v.basis t B₀

theorem present (x : Y₀) (m : x.val ∈ Z₀) :
    ∃ w, ∃ u : Good D w, ∃ y : H, column A (u.mono v.subset) y = x := by
  obtain ⟨w,u,y,d⟩ := m
  exact ⟨w,u,y,Subtype.ext d⟩

theorem on_column (a : B₀.A) (u : Good D w) (y : H) :
    ((U).act a (column A (u.mono v.subset) y)).val =
      A.build y (raw B₀ a ∘ w) :=
  congrArg Subtype.val (along v.basis (Expansion.acts B₀ a) _ _)

theorem same (a d : B₀.A) (x : Y₀) (m : x.val ∈ Z₀) :
    (U).act a x = (U).act d x ↔
      ∀ i ∈ slots x.val, (U).act a (kappa U z₀ i) = (U).act d (kappa U z₀ i) := by
  obtain ⟨w,u,y,rfl⟩ := v.present x m
  have k := u.mono v.subset
  rw [Subtype.ext_iff,v.on_column t a u y,v.on_column t d u y,
    Expansion.compare _ _ ((Expansion.acts B₀ a).good k).1 ((Expansion.acts B₀ d).good k).1]
  simp only [through,(mark_mono v.basis t).injective.eq_iff]
  have e (j : ℕ) :
      raw B₀ a (w j) = raw B₀ d (w j) ↔
      ∀ i ∈ slots (w j), B₀.act a (kappa B₀ z₀ i) = B₀.act d (kappa B₀ z₀ i) := by
    let b : X := ⟨_,k.2 j⟩
    exact (show _ ↔ B₀.act a b = B₀.act d b by
      rw [on_X B₀ a b,on_X B₀ d b,Subtype.ext_iff]).trans
      (v.compare _ _ b (u.2 j))
  constructor
  · intro h i m
    obtain ⟨j,p,q⟩ := (Expansion.dependencies A u.1 y i).mp m
    exact (e j).mp (h j p) i q
  exact fun h j p => (e j).mpr fun i q =>
    h i ((Expansion.dependencies A u.1 y i).mpr ⟨j,p,q⟩)

include l in
theorem test (a : B₀.A) (x : Y₀) (m : x.val ∈ Z₀) :
    ((U).act a x).val ∈ Z₀ ↔
      ∀ i ∈ slots x.val, (U).act a (kappa U z₀ i) ∈ Set.range (kappa U z₀) := by
  obtain ⟨w,u,y,rfl⟩ := v.present x m
  have k := u.mono v.subset
  rw [v.on_column t a u y,l.read A ((Expansion.acts B₀ a).good k).1]
  simp only [in_axis,Function.comp_apply]
  have e (j : ℕ) : raw B₀ a (w j) ∈ D ↔
      ∀ i ∈ slots (w j), B₀.act a (kappa B₀ z₀ i) ∈ Set.range (kappa B₀ z₀) := by
    rw [on_X B₀ a ⟨_,k.2 j⟩]
    exact v.returns _ _ (u.2 j)
  constructor
  · intro h i m
    obtain ⟨j,p,q⟩ := (Expansion.dependencies A u.1 y i).mp m
    exact (e j).mp (h j p) i q
  exact fun h j p => (e j).mpr fun i q =>
    h i ((Expansion.dependencies A u.1 y i).mpr ⟨j,p,q⟩)

end Display
end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Display.present
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Display.on_column
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Display.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Display.test
