import LogicUnity.CrossRepo.JointPinsCardinalDoubleAnchor

/-!
# Order and equivariance below a fixed last seed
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

namespace Anchor

theorem change (p : Anchor B g ρ j z t u x) (h : Band 0 z) (r : Band 0 (ρ t))
    (v : StrictMono q) :
    Anchor B g ρ (q j) z t (shift M _ v u) (shift M _ v x) := by
  cases p with
  | endpt => rw [shift_seed,reindex h]; exact endpt
  | old d a =>
    rw [shift_seed,move_pair a v d.input.2]
    exact old d (v a)
  | added d a b k =>
    rw [Double.natural,←point_shift _ _ v a r]
    exact added d (a.trans (shift_strictMono M _ v).le_apply)
      ((shift_strictMono M _ v b).trans_eq (shift_seed M _ v _)) (by
        rwa [Full.Thin.seed_iff])

variable (l : Spaced B g) (v : Control g ρ z t) (ctl : Control g ρ z d)
include l v ctl

theorem earlier (p : Anchor B g ρ j z t u x) (q : Anchor B g ρ j z d w y)
    (h : u < w) : x < y := by
  cases p with
  | endpt =>
    cases q with
    | endpt => exact (lt_irrefl _ h).elim
    | old _ a => exact (h.asymm (seed_strictMono M a)).elim
    | added _ _ a _ => exact (h.asymm a).elim
  | old e a =>
    cases q with
    | endpt => exact e.above a
    | old f b => exact e.before f a b ((seed_strictMono M).lt_iff_lt.mp h)
    | added _ b c _ =>
      obtain ⟨r,k,o⟩ := v.buffer e
      have u := across l k (seed_band M _).high h
      rw [seed_point] at u
      exact (e.upper a k.1 o).trans (e.mono (u.trans_le (point_le _ _ _ ctl.rank.1))
        (small l ctl b c))
  | added e a b _ =>
    cases q with
    | endpt => exact e.under (small l v a b)
    | old f c => exact f.lower c (small l v a h)
    | added _ r c _ => exact e.mono (separate_points l v.rank ctl.rank.1 a h) (small l ctl r c)

theorem later_raw (p : Anchor B g ρ j z t u x) (q : Anchor B g ρ j z d w y)
    (h : u = w) (r : t < d) (k : ρ t < ρ d) : x < y := by
  cases p with
  | endpt =>
    cases q with
    | endpt => exact (lt_irrefl _ r).elim
    | old f _ => exact (r.asymm f.lt).elim
    | added f _ _ _ => exact (r.asymm f.lt).elim
  | old e a =>
    cases q with
    | endpt => exact e.above a
    | old _ b =>
      obtain rfl := (seed_strictMono M).injective h
      exact shift_strictMono _ _ _ r
    | added _ _ _ n => exact (n ⟨_,h⟩).elim
  | added e _ b n =>
    cases q with
    | endpt => exact (b.ne h).elim
    | old _ _ => exact (n ⟨_,h.symm⟩).elim
    | added _ c a _ =>
      subst w
      exact e.mono (within B g v.rank.1 k _) (small l ctl c a)

end Anchor
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.change
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.earlier
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Anchor.later_raw
