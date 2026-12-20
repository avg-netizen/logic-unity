import LogicUnity.CrossRepo.JointPinsCardinalPairPrepare

/-!
# Correcting the initial point and starting the recursion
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

structure Initial (M : NormalMeasure Ω) (V : Moves ℕ) (p : ℕ → ℕ)
    (f g : ℕ → IterUlt M) : Prop where
  mono : StrictMonoOn f (band p 0)
  low : f (p 0) = seed (M:=M) 0
  top : f (p 1) = seed (M:=M) 1
  step : ∀ i ∈ band p 0, g (V.J i) = up M (f i)
  fix : ∀ i < p 1, kShift M (f i) = f i

variable (M) in
theorem launch (L : Laws V) (a : Orbit V p) :
    ∃ f g, Initial M V p f g ∧ Chart M V p 1 g := by
  obtain ⟨n,g,h,w⟩ := start_chart M L a
  let f (i : ℕ) := if i = 0 then s 0 else row M (p 1) n i
  have t : f 0 = s 0 := if_pos rfl
  have b := a.inc (show 0 < 1 by decide)
  have c : 0 < p 1 := a.zero.symm.trans_lt b
  have v (i : ℕ) (d : i ≠ 0) : f i = row M (p 1) n i := if_neg d
  refine ⟨f,g,⟨?_,by rw [a.zero,t],?_,?_,?_⟩,h⟩
  · intro i m j q l
    have u := row_inc M (p 1) n m.2 q.2 l
    rw [v j (Nat.ne_zero_of_lt l)]
    rcases eq_or_ne i 0 with rfl|e
    · rw [t]
      exact (row_high _ _ _).trans_lt u
    rw [v _ e]
    exact u
  · rw [v _ c.ne',row_last]
  · intro i p'
    rcases eq_or_ne i 0 with rfl|e
    · rw [t,←a.zero,a.step,h.low,a.zero]
      exact (jumps M).2.1.symm
    rw [v _ e]
    exact w i e p'.2
  intro i l
  apply (skip_mover M).fix
  rcases eq_or_ne i 0 with rfl|e
  · rw [t]
    exact seed_strictMono M (show 0 < 1 by decide)
  rw [v _ e]
  exact row_low M l n

variable (M) in
theorem sequence (L : Laws V) (a : Orbit V p) :
    ∃ (f : ℕ → I) (g : ℕ → ℕ → I), Initial M V p f (g 0) ∧
      (∀ n, Chart M V p (n+1) (g n)) ∧
      ∀ n, Advances V (R) (band p (n+1)) (g n) (g (n+1)) := by
  classical
  obtain ⟨f,u,t,b⟩ := launch M L a
  let C (n : ℕ) := {v // Chart M V p (n+1) v}
  let step (n : ℕ) (v : C n) : C (n+1) :=
    ⟨(v.property.extend L a).choose,(v.property.extend L a).choose_spec.1⟩
  let g (n : ℕ) : C n := Nat.rec (motive:=C) ⟨u,b⟩ step n
  exact ⟨f,fun n => (g n).val,t,fun n => (g n).property,
    fun n => ((g n).property.extend L a).choose_spec.2⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.launch
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.sequence
