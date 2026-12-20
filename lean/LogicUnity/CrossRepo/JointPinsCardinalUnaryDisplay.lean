import LogicUnity.CrossRepo.JointPinsCardinalUnaryReturn

/-!
# A simultaneous order model with two-sided return

Every placement tracking the prescribed words gives an ordered
algebra over the label domain. On every label it matches the
specified omissions. Every old label has the exact comparison
and return laws for all terms.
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


structure Display (D X : Set I) (B : EmbeddingAlgebra X) (z : B.A) : Prop
    extends Expansion.Bare D X B z where
  returns : ∀ a (x : X), x.val ∈ D →
    ((B.act a x).val ∈ D ↔ ∀ i ∈ slots x.val, B.act a (kappa B z i) ∈ Set.range (kappa B z))

namespace Chart
variable {f : IterUlt M → IterUlt M} {B₀ : EmbeddingAlgebra.{0,v} ℕ} {z₀ : B₀.A}
variable (v : Domain D) (h : Full.Tracks S B₀ z₀ e) (j : kappa B₀ z₀ 0 = 0)
variable (m : OrderCopy (h.place j) D f)
local notation "P" => kappa B₀ z₀
local notation "Q" => v.algebra (iso m) B₀
local notation "A₀" => f '' D

theorem at_index (a : B₀.A) (i : ℕ) :
    (Q).act a (kappa Q z₀ i) = v.index (iso m) (B₀.act a (P i)) := by
  rw [v.orbit]
  exact v.point _ (B₀.act_strictMono a) _

theorem in_axis (a : B₀.A) (i : ℕ) :
    (Q).act a (kappa Q z₀ i) ∈ Set.range (kappa Q z₀) ↔ B₀.act a (P i) ∈ Set.range P := by
  rw [at_index v h j m]
  simp only [Set.mem_range,v.orbit,(v.index_mono (iso m)).injective.eq_iff]

theorem display : Display D A₀ Q z₀ := by
  have r (a : B₀.A) (x : A₀) (d : x.val ∈ D) :
      ((Q).act a x).val ∈ D ↔ ∀ i ∈ slots x.val, (Q).act a (kappa Q z₀ i) ∈ Set.range (kappa Q z₀) := by
    simp only [in_axis v h j m]
    exact test v m _ d (B₀.act_strictMono a)
  refine ⟨⟨cover v m,?_,?_,fun a x d => (r a x d).mp,?_,v.locally_finite _ _⟩,r⟩
  · intro i
    rw [v.orbit]
    exact seed v m _
  · intro n x d
    rw [v.word]
    exact shifts v m x d (B₀.act_strictMono _) (skipAt_mono _) (fun i => orbit_shift _ _ _)
  intro a b x d
  simp only [at_index v h j m,(v.index_mono (iso m)).injective.eq_iff]
  exact compare v m x d (B₀.act_strictMono a) (B₀.act_strictMono b)

theorem matched : Full.Matches S A₀ Q z₀ := by
  refine ⟨fun _ _ l => l,(display v h j m).axis,?_⟩
  intro n b x
  obtain ⟨y,rfl⟩ := (iso m).surjective x
  rw [v.word]
  change (v.act (iso m) (B₀.act_strictMono (uWord B₀ z₀ n)) (iso m y)).val = _
  rw [v.along]
  exact m.along (B₀.act_strictMono _) (skipAt_mono _) (h.keeps n b) _ y.property

end Chart
end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Display
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.at_index
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.in_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.display
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.matched
