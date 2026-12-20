import LogicUnity.CrossRepo.JointPinsCardinalUnaryInverse

/-!
# Order copies on one-slot input

Arbitrary profiles and all their reindexing symmetries may be
prescribed at the full bound on one-slot input.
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

namespace Placement
variable (v : Full.Placement p e) (B : Columns.Tails Ω) (g : Ω → Ω)
local notation "P" => shift M _ v.blocks.mono

theorem increasing (a : Spaced B g) (m : ∀ x ∈ F, Single x)
    (d : ∀ x ∈ F, Fits g (origin x)) : StrictMonoOn (move v B g) F := by
  intro x l y k h
  rcases (m _ k).classify with r|⟨j,z,u,rfl⟩
  · rw [low _ _ _ r,low _ _ _ (h.trans r)]
    exact h
  rw [on_line _ _ _ u]
  rcases (m _ l).classify with r|⟨i,t,w,rfl⟩
  · rw [low _ _ _ r]
    exact r.trans_le (lower_point a u (placed v _))
  rw [on_line _ _ _ w]
  rcases lt_trichotomy i j with b|rfl|b
  · have f := d _ l
    rw [origin_line w] at f
    exact separate_points a f u (placed v _) (v.mono b)
  · exact within B g w ((strict _).lt_iff_lt.mp h) _
  exact (h.asymm ((u.line j).earlier (w.line i) b)).elim

theorem order_copy (a : Spaced B g) (m : ∀ x ∈ F, Single x)
    (d : ∀ x ∈ F, Fits g (origin x)) : OrderCopy v F (move v B g) := by
  refine ⟨increasing v B g a m d,back v B g,?_,?_⟩
  · have e' : move v B g ∘ s = trim g ∘ e := funext (at_seed v B g)
    rw [e']
    exact (Profile.identity e).trim (a.mono B)
  exact fun j k r x h => commutes v B g j k r (m x h)

theorem exists_copy (l : First.Small F) (m : ∀ x ∈ F, Single x) :
    ∃ f, OrderCopy v F f := by
  obtain ⟨B⟩ := Columns.tails M
  obtain ⟨g,a,k⟩ := Unary.choose B (l.image origin)
    (by rintro _ ⟨x,_,rfl⟩;exact origin_band _)
  exact ⟨_,order_copy v B g a m (fun x h => k _ ⟨_,h,rfl⟩)⟩

end Placement
end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Placement.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Placement.order_copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Placement.exists_copy
