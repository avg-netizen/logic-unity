import LogicUnity.CrossRepo.JointPinsCardinalDoubleAction

/-!
# Strict order on the recorded terms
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

variable {ρ : IterUlt M → IterUlt M} {u : IterUlt M}

namespace Label
variable {A C : Label M (IterUlt M)} {V W : Label M ℕ}

namespace Room
variable (v : Room B g h ρ A) (w : Room B g h ρ C)
include v w

theorem old_last (a : A.high = s i) (b : C.high = s i)
    (l : A.cap < C.cap ∨ A.cap = C.cap ∧
      (A.low < C.low ∨ A.low = C.low ∧ A.raw < C.raw))
    (r : A.raw < C.raw → ρ A.raw < ρ C.raw) : land B g h ρ A < land B g h ρ C := by
  have p := A.anchored (B:=B) (g:=g) (h:=h) (ρ:=ρ) v.low a
  have q := C.anchored (B:=B) (g:=g) (h:=h) (ρ:=ρ) w.low b
  rcases l with m|⟨d,u⟩
  · exact (Anchor.upper v.spaced v.control p).trans_lt
      (Anchor.lower w.spaced w.control q m)
  have e := v.control
  rw [d] at e p
  rcases u with m|⟨m,l⟩
  · exact Anchor.earlier v.spaced e w.control p q m
  exact Anchor.later_raw v.spaced e w.control p q m l (r l)

theorem fresh (a : A.high ∉ Set.range s) (b : A.high = C.high)
    (l : A.cap < C.cap ∨ A.cap = C.cap ∧
      (A.low < C.low ∨ A.low = C.low ∧ A.raw < C.raw))
    (r : A.raw < C.raw → ρ A.raw < ρ C.raw) : land B g h ρ A < land B g h ρ C := by
  have t : C.cap ≠ s 0 := by
    intro m
    rcases l with u|⟨e,d|⟨k,q⟩⟩
    · exact ((u.trans_eq m).not_ge A.test.band.1)
    · exact d.not_ge (((C.endpoint m).trans b.symm).trans (A.endpoint (e.trans m)).symm).le
    have u := A.eq.mp (A.endpoint (e.trans m))
    have j := C.eq.mp (C.endpoint m)
    exact q.ne (u.trans ((congrArg _ e).trans j.symm))
  have c : C.high ∉ Set.range s := b ▸ a
  have e := payload_lt (C:=C) v.radix v.small l r
  rw [land,if_neg a,land,if_neg c,if_neg t,←b]
  split
  · exact (le_put B _ _).trans_lt (Unary.offset B _ e)
  exact Unary.offset B _ e

theorem compare (l : Before A C) (r : A.raw < C.raw → ρ A.raw < ρ C.raw) :
    land B g h ρ A < land B g h ρ C := by
  rcases l with d|⟨d,m⟩
  · exact (v.stop d).trans_le w.start
  by_cases a : A.high ∈ Set.range s
  · obtain ⟨i,k⟩ := a
    exact v.old_last w k.symm (d.symm.trans k.symm) m r
  exact v.fresh w a d m r

end Room
end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Room.old_last
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Room.fresh
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Room.compare
