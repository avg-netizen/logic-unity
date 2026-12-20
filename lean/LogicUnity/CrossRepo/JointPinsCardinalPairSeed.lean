import LogicUnity.CrossRepo.JointPinsCardinalPairActual

/-!
# Room at the original seeds

Multiples of a seed are given by the ordinal arithmetic previously
constructed for one omission. In particular the first positive
multiple is exactly the seed itself.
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

theorem just (l : x < y) : nxt x ≤ y :=
  le_of_not_gt fun h => l.not_ge ((Unary.next x).2 y h)

theorem increase : StrictMono (Unary.succ (M:=M)) :=
  fun _ _ h => (just h).trans_lt (Unary.next _).1

variable (M) in
theorem low_digit (i : ℕ) (h : x < s i) : combine i O x = x := by
  have aux : ∀ t : I, t < s i → combine i O t = t := by
    intro t
    apply WellFounded.induction wellFounded_lt t
    intro u ih l
    have w : u < start i one := (within i O).le_apply.trans_lt (step (Unary.next O).1 l _)
    have r : first i u = O := le_antisymm
      ((Unary.next O).2 _ ((start_bound _ _ _).mp w)) (least _)
    have e := recover i u
    rw [r] at e
    rcases (last_le i u).eq_or_lt with q|q
    · rwa [q] at e
    exact (q.ne ((ih _ q (q.trans l)).symm.trans e)).elim
  exact aux _ h

variable (M) in
theorem first_step (i : ℕ) : start i one = s i := by
  rcases lt_trichotomy (start i one) (s i) with h|h|h
  · have a : combine i O (start i one) < start i one := step (Unary.next O).1 h _
    exact (a.ne (low_digit M _ h)).elim
  · exact h
  have r : first i (s i) = O := le_antisymm
    ((Unary.next O).2 _ ((start_bound _ _ _).mp h)) (least _)
  have e := recover i (s i)
  rw [r,low_digit M _ (small _ _)] at e
  exact ((small _ _).ne e).elim

theorem recur (h : i < j) : start i (s j) = s j := by
  rw [←first_step M j,absorb h]

variable (M) in
theorem still_succ (h : (R).Still x) : (R).Still (nxt x) := by
  change K₀ x = J₀ x at h
  change K₀ (nxt x) = J₀ (nxt x)
  rw [kShift,up,Unary.succ_shift,Unary.succ_shift]
  exact congrArg Unary.succ h

variable (M) in
theorem still_zero : (R).Still O :=
  (shift_zero skipSecond_strict).trans (shift_zero succ_strict).symm

variable (M) in
theorem still_one : (R).Still one := still_succ M (still_zero M)

variable (M) in
theorem still_two : (R).Still two := still_succ M (still_one M)

variable (M) in
theorem high_seed (i : ℕ) : (R).Still (s (i+1)) := by
  rw [←show J₀ (s i) = s (i+1) from shift_seed M _ succ_strict i]
  exact range_still M _

variable (M) in
theorem jumps : K₀ (s 0) = s 0 ∧ J₀ (s 0) = s 1 ∧ K₀ (s 1) = s 2 :=
  ⟨shift_seed M _ skipSecond_strict 0,shift_seed M _ succ_strict 0,shift_seed M _ skipSecond_strict 1⟩

variable (M) in
theorem no_still : ¬ (R).Still (s 0) := by
  intro h
  exact (seed_strictMono M (show 0 < 1 by decide)).ne
    ((jumps M).1.symm.trans (Eq.trans h (jumps M).2.1))

variable (M) in
theorem one_low : one < s 0 :=
  (just (below M 0)).lt_of_ne fun e => no_still M (e ▸ still_one M)

variable (M) in
theorem two_low : two < s 0 :=
  (just (one_low M)).lt_of_ne fun e => no_still M (e ▸ still_two M)

variable (M) in
theorem next_low : nxt (s 0) < s 1 := by
  have t := seed_strictMono M (show 0 < 1 by decide)
  refine (just t).lt_of_ne fun e => ?_
  have d : K₀ (nxt (s 0)) = nxt (s 0) :=
    (Unary.succ_shift skipSecond_strict _).trans (congrArg Unary.succ (jumps M).1)
  rw [e,(jumps M).2.2] at d
  exact (seed_strictMono M (show 1 < 2 by decide)).ne d.symm

variable (M) in
theorem companions : (R).Same (s 0) (nxt (s 0)) := by
  refine ⟨?_,fun h => ((Unary.next (s 0)).1).asymm ((laws M).lt h)⟩
  have d : K₀ (nxt (s 0)) = nxt (s 0) :=
    (Unary.succ_shift skipSecond_strict _).trans (congrArg Unary.succ (jumps M).1)
  change ¬ J₀ (s 0) < K₀ (nxt (s 0))
  rw [(jumps M).2.1,d]
  exact (next_low M).asymm

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.first_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.recur
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.companions
