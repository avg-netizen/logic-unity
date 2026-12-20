import LogicUnity.CrossRepo.JointPinsCardinalDoubleDecode

/-!
# The last coordinate is an original seed

An earlier seed gives the original binary term. For an earlier
nonseed label we instead use the common curve, evaluated high
enough to separate it from all the original binary terms.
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

namespace Double
open Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z : IterUlt M} {p q r : ℕ → ℕ}
variable {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {ρ : IterUlt M → IterUlt M} {u w : IterUlt M}

structure Control (g : Ω → Ω) (ρ : I → I) (z t : I) : Prop where
  cap : Unary.Fits g z
  rank : Unary.Fits g (ρ t)
  buffer : Gap z t → ∃ y, Unary.Fits g y ∧ t < run z 1 y

inductive Anchor (B : Columns.Tails Ω) (g : Ω → Ω) (ρ : I → I) (j : ℕ) (z : I) :
    I → I → I → Prop
  | endpt : Anchor B g ρ j z (up M z) (s j) (line j z)
  | old {i : ℕ} {t : I} (v : Gap z t) (l : i < j) : Anchor B g ρ j z t (s i) (pair l t)
  | added {m t : I} (v : Gap z t) (a : s 0 ≤ m) (b : m < s j) (k : m ∉ Set.range s) :
      Anchor B g ρ j z t m (run z j (point B g m (ρ t)))

namespace Anchor
variable (l : Spaced B g) (v : Control g ρ z t)

theorem unique_aux (p : Anchor B g ρ j z t u x) (q : Anchor B g ρ j z d w y)
    (r : t = d) (h : u = w) : x = y := by
  cases p with
  | endpt =>
    cases q with
    | endpt => rfl
    | old f _ => exact (r.not_gt f.lt).elim
    | added f _ _ _ => exact (r.not_gt f.lt).elim
  | old e a =>
    cases q with
    | endpt => exact (r.not_lt e.lt).elim
    | old _ _ =>
      obtain rfl := (seed_strictMono M).injective h
      rw [r]
    | added _ _ _ n => exact (n ⟨_,h⟩).elim
  | added e _ b n =>
    cases q with
    | endpt => exact (b.ne h).elim
    | old _ _ => exact (n ⟨_,h.symm⟩).elim
    | added _ c a _ => rw [h,r]

theorem unique (p : Anchor B g ρ j z t u x) (q : Anchor B g ρ j z t u y) : x = y :=
  p.unique_aux q rfl rfl

include l v in
theorem small (a : s 0 ≤ u) (b : u < s j) : point B g u (ρ t) < s j := by
  simpa only [Full.Thin.fixes] using across l v.rank a b

include l v

theorem upper (p : Anchor B g ρ j z t u x) : x ≤ line j z := by
  cases p with
  | endpt => exact le_rfl
  | old d a => exact (d.above a).le
  | added d a b _ => exact (d.under (small l v a b)).le

theorem lower (p : Anchor B g ρ j z t u x) (m : y < z) : line j y < x := by
  cases p with
  | endpt => exact strict _ m
  | old d a => exact d.over a m
  | added d a b _ =>
    exact d.unary_below m (lower_point l v.rank.1 a) (small l v a b)

theorem bottom (p : Anchor B g ρ j z t u x) : s j ≤ x := by
  cases p with
  | endpt => exact (v.cap.1.line _).1
  | old d a => exact (d.holds a).1
  | added d a b _ =>
    rw [←line_seed]
    exact (d.unary_below d.high (lower_point l v.rank.1 a) (small l v a b)).le

end Anchor
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Control
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.bottom
