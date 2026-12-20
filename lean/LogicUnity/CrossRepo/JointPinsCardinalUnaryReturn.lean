import LogicUnity.CrossRepo.JointPinsCardinalUnaryAlgebra

/-!
# Returns to old labels

The graph, return test and agreement test for the old labels use
only the inverse on the range and strictness on the chosen domain.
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

namespace Chart
variable {f : IterUlt M → IterUlt M} {t : Full.Placement p e}
variable (v : Domain D) (m : OrderCopy t D f)
local notation "P" => shift M _ t.blocks.mono
local notation "A₀" => f '' D

noncomputable def iso (m : OrderCopy t D f) : D ≃o (f '' D) :=
  StrictMono.orderIsoOfSurjective (fun x : D => (⟨f x.val,Set.mem_image_of_mem _ x.property⟩ : f '' D))
    (fun x y h => m.mono x.property y.property h) (by
      rintro ⟨_,x,b,rfl⟩
      exact ⟨⟨x,b⟩,rfl⟩)

include v m

theorem cover : D ⊆ A₀ :=
  fun _ l => ⟨_,v.maps t.blocks.mono l,m.inverse _⟩

theorem seed (i : ℕ) : (v.index (iso m) (p i)).val = s i :=
  (congrArg f (shift_seed M _ t.blocks.mono i).symm).trans (m.inverse _)

theorem old (x : A₀) (l : x.val ∈ D) :
    iso m ⟨_,v.maps t.blocks.mono l⟩ = x := Subtype.ext (m.inverse _)

theorem acts (x : A₀) (l : x.val ∈ D) (a : StrictMono q) :
    v.act (iso m) a x = iso m ⟨_,v.maps (a.comp t.blocks.mono) l⟩ := by
  exact (congrArg _ (old v m x l).symm).trans ((v.along _ a _).trans (congrArg (iso m)
    (Subtype.ext (shift_comp M _ _ a t.blocks.mono x.val).symm)))

theorem shifts (x : A₀) (l : x.val ∈ D) (a : StrictMono q) (b : StrictMono r)
    (u : ∀ i, q (p i) = p (r i)) :
    (v.act (iso m) a x).val = shift M _ b x.val := by
  rw [acts v m x l a]
  change f _ = _
  have d : shift M _ (a.comp t.blocks.mono) x.val = P (shift M _ b x.val) := by
    rw [←shift_comp]
    exact (slot_agree _ _ _).mpr fun i _ => u i
  exact (congrArg f d).trans (m.inverse _)

theorem test (x : A₀) (l : x.val ∈ D) (a : StrictMono q) :
    (v.act (iso m) a x).val ∈ D ↔ ∀ i ∈ slots x.val, q (p i) ∈ Set.range p := by
  let z : D := ⟨_,v.maps (a.comp t.blocks.mono) l⟩
  have h : (iso m z).val ∈ D ↔ z.val ∈ Set.range P := by
    constructor
    · intro u
      exact ⟨_,congrArg Subtype.val ((iso m).injective (old v m _ u))⟩
    rintro ⟨w,d⟩
    have k := v.reflects t.blocks.mono w (d.symm ▸ z.property)
    change f z.val ∈ D
    exact (show f z.val = w from (congrArg f d.symm).trans (m.inverse _)).symm ▸ k
  rw [acts v m x l a,h,range_iff]
  change (∀ i ∈ slots (shift M _ (a.comp t.blocks.mono) x.val), i ∈ Set.range p) ↔ _
  rw [slots_shift]
  constructor
  · exact fun b _ u => b _ (Finset.mem_image_of_mem _ u)
  rintro b _ h
  obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp h
  exact b _ u

theorem compare (x : A₀) (l : x.val ∈ D) (a : StrictMono q) (b : StrictMono r) :
    v.act (iso m) a x = v.act (iso m) b x ↔
      ∀ i ∈ slots x.val, q (p i) = r (p i) := by
  rw [acts v m x l a,acts v m x l b,(iso m).injective.eq_iff,Subtype.ext_iff]
  exact slot_agree _ _ _

end Chart
end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.iso
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.acts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.shifts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Chart.compare
