import LogicUnity.CrossRepo.JointPinsCardinalUnaryLift

/-!
# Simultaneous realization on elementary signed carriers

The old and new orders are actual suborders of the iterate.
The old order is closed under shifts and reflects their ranges.
All the remaining data of a pattern are retained, including
the full comparison and return laws and the two kinds of movers.
The stronger native witness closure is treated separately.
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


structure Model (D X : Set I) (B : EmbeddingAlgebra X) (z : B.A) : Prop
    extends Display D X B z where
  domain : Domain D
  smaller : Products.Carrier D
  carrier : Products.Carrier X
  signed : ∀ b n x y, E n x y ↔ E n (B.act b ∘ x) (B.act b ∘ y)
  pins : ∀ b, Mover (B.act b) (B.crit b)
  images : ∀ b, MoverI (B.act b) (B.crit b)
  elem : ∀ b, Elementary (B.act b)
  cores : ∀ b, Core ((B.crit b).val) ∧ CoreI ((B.crit b).val)


namespace Display
open Expansion
variable {B₀ : EmbeddingAlgebra.{u,v} X} {z₀ : B₀.A}
variable (v : Display D X B₀ z₀) (l : Filled D) (t : Pointed A g)
local notation "Y₀" => hull A X
local notation "Z₀" => hull A D
local notation "U" => Expansion.algebra v.basis t B₀

theorem old (n : ℕ) (x : Y₀) (m : x.val ∈ Z₀) :
    ((U).act (uWord U z₀ n) x).val = omitSlot M n x.val := by
  obtain ⟨w,u,y,rfl⟩ := v.present x m
  rw [Expansion.word]
  exact shift_on v.basis (Expansion.acts B₀ (uWord B₀ z₀ n)) (u.mono v.subset) y (skipAt_mono n)
    (fun i => (on_X _ _ ⟨_,v.subset (u.2 i)⟩).trans (v.moves n _ (u.2 i)))

include l in
theorem model (d : Ready A) : Model Z₀ Y₀ U z₀ :=
  ⟨⟨⟨Expansion.subset A v.subset,v.toBare.seed t,v.old t,fun a x m => (v.test l t a x m).mp,
      v.same t,Expansion.locally_finite v.basis t B₀ v.bounded⟩,v.test l t⟩,
    l.domain A t,carrier d l.seeds,carrier d v.basis,signed_act v.basis t B₀ d,
    pins v.basis t B₀ d,images v.basis t B₀ d,elem_act v.basis t B₀ d,
    fun b => (Expansion.core v.basis t B₀ d b).2.2⟩

end Display

variable {B₀ : EmbeddingAlgebra.{u,v} X} {z₀ : B₀.A}

theorem Model.restrict (v : Model D X B₀ z₀) (b : T ⊆ D) (l : PairSlots.Reflect T)
    (L : ComposeLaws B₀) : Full.Pattern T X B₀ z₀ := by
  have m : Expansion.Bare T X B₀ z₀ :=
    ⟨b.trans v.subset,v.axis,fun n x e => v.moves n x (b e),
      fun a x e u => v.back a x (b e) (b u),fun a d x e => v.compare a d x (b e),v.bounded⟩
  exact ⟨l,m.subset,v.carrier,v.axis,m.moves,m.test l L,m.compare,v.signed,v.pins,v.images,
    v.elem,v.bounded⟩

theorem Model.pattern (v : Model D X B₀ z₀) (h : Native D) :
    Full.Pattern D X B₀ z₀ :=
  ⟨⟨⟨h,v.domain.seeds,v.domain.maps⟩,v.domain.reflects⟩,v.subset,v.carrier,v.axis,v.moves,
    v.returns,v.compare,v.signed,v.pins,v.images,v.elem,v.bounded⟩

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Model
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Display.old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Display.model
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Model.restrict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Model.pattern
