import LogicUnity.CrossRepo.JointPinsCardinalDoubleLand

/-!
# Equivariance and separation of distinct last labels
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

namespace Label
variable {A C : Label M (IterUlt M)} {V W : Label M ℕ}

theorem land_shift (B : Columns.Tails Ω) (g h : Ω → Ω) (k : s 0 ≤ A.low)
    (v : Band 0 (ρ A.raw)) (l : StrictMono q) :
    shift M _ l (land B g h ρ A) = land B g h ρ (A.map (shift_strictMono M _ l)) := by
  by_cases a : A.high ∈ Set.range s
  · obtain ⟨i,m⟩ := a
    have f := (A.anchored (B:=B) (g:=g) (h:=h) (ρ:=ρ) k m.symm).change A.test.band v l
    have d : shift M _ l A.high = s (q i) := by rw [←m,shift_seed]
    exact f.unique (anchored (A:=A.map (shift_strictMono M _ l))
      (B:=B) (g:=g) (h:=h) (ρ:=ρ) (k.trans (shift_strictMono M _ _).le_apply) d)
  have d : (A.map (shift_strictMono M _ l)).high ∉ Set.range s :=
    fun m => a ((Full.Thin.seed_iff _ _).mp m)
  rw [land,if_neg a,land,if_neg d]
  have t : top ((A.map (shift_strictMono M _ l)).high) = q (top A.high) :=
    ((at_top (k.trans A.le)).shift l).top_eq
  rw [t]
  by_cases e : A.cap = s 0
  · rw [if_pos e,if_pos (show (A.map (shift_strictMono M _ l)).cap = s 0 from e),←Full.Thin.natural]
    rfl
  rw [if_neg e,if_neg (show (A.map (shift_strictMono M _ l)).cap ≠ s 0 from e),
    ←Unary.natural,payload_shift l v,←Full.Thin.natural]
  rfl

structure Room (B : Columns.Tails Ω) (g h : Ω → Ω) (ρ : I → I) (A : Label M I) : Prop where
  low : s 0 ≤ A.low
  spaced : Spaced B g
  control : Control g ρ A.cap A.raw
  radix : A.high < unaryAt M (top A.high) h
  small : ρ A.raw < unaryAt M 0 h
  offset : A.high ∉ Set.range s → payload h ρ A (top A.high) < trim g A.high

namespace Room
variable (v : Room B g h ρ A)
include v

theorem high : s 0 ≤ A.high := v.low.trans A.le

theorem start : trim g A.high ≤ land B g h ρ A := by
  by_cases a : A.high ∈ Set.range s
  · obtain ⟨i,m⟩ := a
    rw [←m,Full.Thin.fixes]
    exact Anchor.bottom v.spaced v.control (A.anchored (B:=B) (g:=g) (h:=h) (ρ:=ρ) v.low m.symm)
  rw [land,if_neg a]
  split
  · exact le_rfl
  exact le_put _ _ _

theorem stop (l : A.high < y) : land B g h ρ A < trim g y := by
  by_cases a : A.high ∈ Set.range s
  · obtain ⟨i,m⟩ := a
    apply (Anchor.upper v.spaced v.control
      (A.anchored (B:=B) (g:=g) (h:=h) (ρ:=ρ) v.low m.symm)).trans_lt
    have t := across v.spaced v.control.cap (seed_band M i).high (m.trans_lt l)
    rwa [seed_point] at t
  rw [land,if_neg a]
  split
  · exact Full.Thin.mono (v.spaced.mono B) l
  exact (Unary.offset B _ (v.offset a)).trans (v.spaced.offset a l)

end Room
end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.land_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Room
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Room.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Room.start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Room.stop
