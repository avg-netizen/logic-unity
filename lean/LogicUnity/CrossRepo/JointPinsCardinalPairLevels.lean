import LogicUnity.CrossRepo.JointPinsCardinalPairSeed

/-!
# Preserving two comparisons on reserved intervals

Integer powers of the second seed commute with the two shifts up to
the same change of scale on their outputs. A multiple of the third
seed is a multiple of every one of those powers.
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

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

variable {x y z a b d : IterUlt M} {n i j m : ℕ}
local notation "R" => actual M
local notation "J₀" => up M
local notation "K₀" => kShift M

open AnySlot
local notation "O" => zero M
local notation "nxt" => Unary.succ
local notation "one" => nxt O
local notation "two" => nxt one

local notation "scale" => start (M:=M) 1
local notation "high" => start (M:=M) 2

def Multiple (n : ℕ) (x : I) := ∃ a, scale^[n] a = x

def Deep (x : I) := ∃ a, high a = x

theorem Multiple.weaken (h : Multiple (n+1) x) : Multiple n x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨scale a, (Function.iterate_succ_apply _ _ _).symm⟩

theorem Multiple.lower (h : Multiple n x) (l : i ≤ n) : Multiple i x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨scale^[n-i] a,by rw [←Function.iterate_add_apply,Nat.add_sub_of_le l]⟩

theorem Deep.all (h : Deep x) (n : ℕ) : Multiple n x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,Function.iterate_fixed (absorb (show 1 < 2 by decide) _) n⟩

theorem Multiple.J (h : Multiple 1 x) : Deep (J₀ x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨J₀ a,(shift_start succ_strict 1 a).symm⟩

theorem Multiple.K (h : Multiple 1 x) : Deep (K₀ x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨K₀ a,(shift_start skipSecond_strict 1 a).symm⟩

theorem raised (n : ℕ) (x : I) :
    J₀ (scale^[n] x) = high^[n] (J₀ x) ∧ K₀ (scale^[n] x) = high^[n] (K₀ x) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply,(ih _).1,(ih _).2,
      show J₀ (scale x) = high (J₀ x) from shift_start succ_strict 1 _,
      show K₀ (scale x) = high (K₀ x) from shift_start skipSecond_strict 1 _]
    exact ⟨rfl,rfl⟩

theorem still_scale (n : ℕ) (x : I) :
    (R).Still (scale^[n] x) ↔ (R).Still x := by
  change K₀ (scale^[n] x) = J₀ (scale^[n] x) ↔ K₀ x = J₀ x
  rw [(raised _ _).1,(raised _ _).2,((start_mono _).iterate n).injective.eq_iff]

theorem before_scale (n : ℕ) (x y : I) :
    (R).Before (scale^[n] x) (scale^[n] y) ↔ (R).Before x y := by
  change J₀ (scale^[n] x) < K₀ (scale^[n] y) ↔ J₀ x < K₀ y
  rw [(raised _ _).1,(raised _ _).2,((start_mono _).iterate n).lt_iff_lt]

theorem same_scale (n : ℕ) (h : (R).Same x y) :
    (R).Same (scale^[n] x) (scale^[n] y) :=
  ⟨fun l => h.1 ((before_scale _ _ _).mp l),fun l => h.2 ((before_scale _ _ _).mp l)⟩

theorem paired (x a : I) :
    J₀ (combine 1 x a) = combine 2 (J₀ x) (J₀ a) ∧
    K₀ (combine 1 x a) = combine 2 (K₀ x) (K₀ a) :=
  ⟨shift_combine succ_strict 1 _ _,shift_combine skipSecond_strict 1 _ _⟩

theorem still_pair (h : (R).Still x) :
    (R).Still (combine 1 x a) ↔ (R).Still a := by
  change K₀ x = J₀ x at h
  change K₀ (combine 1 x a) = J₀ (combine 1 x a) ↔ K₀ a = J₀ a
  rw [(paired _ _).1,(paired _ _).2,h,(within _ _).injective.eq_iff]

theorem before_pair (h : (R).Still x) :
    (R).Before (combine 1 x a) (combine 1 x b) ↔ (R).Before a b := by
  change K₀ x = J₀ x at h
  change J₀ (combine 1 x a) < K₀ (combine 1 x b) ↔ J₀ a < K₀ b
  rw [(paired _ _).1,(paired _ _).2,h,(within _ _).lt_iff_lt]

theorem same_pair (h : (R).Still x) (v : (R).Same a b) :
    (R).Same (combine 1 x a) (combine 1 x b) :=
  ⟨fun l => v.1 ((before_pair h).mp l),fun l => v.2 ((before_pair h).mp l)⟩

theorem room (h : ¬ (R).Still x) (l : a < s 1) :
    (R).Same (scale x) (combine 1 x a) := by
  refine ⟨?_,fun q => ((laws M).lt q).not_ge (start_le 1 _ _)⟩
  have q : K₀ a < s 2 := lt_of_lt_of_eq ((R).km l) (jumps M).2.2
  change ¬ J₀ (combine 1 x O) < K₀ (combine 1 x a)
  rw [(paired _ _).1,(paired _ _).2]
  exact (step ((laws M).shorter h) q _).asymm

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Deep.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Multiple.J
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.raised
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.still_scale
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.before_scale
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.room
