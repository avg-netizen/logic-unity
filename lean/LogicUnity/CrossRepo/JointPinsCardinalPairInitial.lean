import LogicUnity.CrossRepo.JointPinsCardinalPairRestore

/-!
# Preparing the first finite band

The second action fixes every input strictly below the second seed.
We can therefore separate the finitely many inputs on the first band
by arbitrary finite powers of the first seed. Their first images then
have the required reservation.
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
variable {V : Moves ℕ} {p : ℕ → ℕ} {k : ℕ}
variable {f g : ℕ → IterUlt M}

theorem below_one (h : x < s 1) : nxt x < s 1 := by
  refine (just h).lt_of_ne fun e => ?_
  have d : K₀ (nxt x) = nxt x :=
    (Unary.succ_shift skipSecond_strict _).trans (congrArg Unary.succ ((skip_mover M).fix x h))
  rw [e,(jumps M).2.2] at d
  exact (seed_strictMono M (show 1 < 2 by decide)).ne d.symm

theorem small_steps (h : x < s 1) (n : ℕ) : (start 0)^[n] x < s 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact closed (show 0 < 1 by decide) ih (below M 1)

theorem raised_first (x : I) (n : ℕ) : Multiple n (J₀ ((start 0)^[n] x)) := by
  refine ⟨J₀ x,?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (start 0),ih]
    exact (shift_start succ_strict 0 _).symm

noncomputable def row (M : NormalMeasure Ω) (k n i : ℕ) :=
  if i = k then seed (M:=M) 1 else
    (start 0)^[n] ((Unary.succ)^[i] (seed (M:=M) 0))

variable (M) in
theorem row_last (k n : ℕ) : row M k n k = s 1 := if_pos rfl

variable (M) in
theorem row_low (l : i < k) (n : ℕ) : row M k n i < s 1 := by
  rw [row,if_neg l.ne]
  apply small_steps
  clear l
  induction i with
  | zero => exact seed_strictMono M (show 0 < 1 by decide)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact below_one ih

variable (M) in
theorem row_high (k n : ℕ) : s 0 ≤ row M k n 0 := by
  rw [row]
  split
  · exact (seed_strictMono M (show 0 < 1 by decide)).le
  exact ((start_mono 0).iterate n).le_apply

variable (M) in
theorem row_inc (k n : ℕ) : StrictMonoOn (row M k n) (Set.Iic k) := by
  intro i _ j t l
  have h : j ≤ k := t
  have a := l.trans_le h
  rcases h.eq_or_lt with rfl|b
  · rw [row_last]
    exact row_low _ a _
  rw [row,row,if_neg a.ne,if_neg b.ne]
  have g : StrictMono (fun j : ℕ => (nxt^[j]) (s 0)) :=
    strictMono_nat_of_lt_succ fun j => by
      rw [Function.iterate_succ_apply']
      exact (Unary.next _).1
  exact ((start_mono _).iterate _) (g l)

variable (M) in
theorem row_multiple (k n i : ℕ) : Multiple n (J₀ (row M k n i)) := by
  rw [row]
  split
  · rw [show J₀ (s 1) = s 2 from shift_seed M _ succ_strict 1]
    exact Deep.all ⟨_,first_step M 2⟩ _
  exact raised_first _ _

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.small_steps
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.raised_first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.row_inc
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.row_multiple
