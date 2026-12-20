import LogicUnity.CrossRepo.JointPinsCardinalPairSpace

/-!
# Filling a reserved interval

Two powers suffice for a single insertion. Inside a class one
additional positive digit gives a point with a lower companion.
At a class boundary we have room for both kinds of points and
for a further boundary witness.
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

theorem inside (p : Multiple (n+1) x) (q : Multiple (n+1) y) (l : x < y)
    (d : ¬(R).Still x) :
    ∃ z, x < z ∧ z < y ∧ Nice (R) (Multiple n) z ∧ (R).Same x z := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  have r := ((start_mono _).iterate (n+1)).lt_iff_lt.mp l
  have g := mt (still_scale _ _).mpr d
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  have m : StrictMono (scale^[n]) := (start_mono 1).iterate n
  have h : scale^[n] (scale a) < scale^[n] (combine 1 a one) :=
    m (within _ _ (Unary.next _).1)
  have w : one < s 1 := (one_low M).trans (seed_strictMono M (by decide))
  have u := same_scale n (room g w)
  exact ⟨_,h,m (step r w _),⟨⟨_,rfl⟩,fun _ => ⟨_,⟨_,rfl⟩,h,u⟩⟩,u⟩

theorem fresh (p : Multiple (n+2) x) (q : Multiple (n+2) y) (l : x < y)
    (d : (R).Still x) (E : Prop) :
    ∃ z, x < z ∧ z < y ∧ Nice (R) (Multiple n) z ∧
      Space (R) (Multiple n) z y ∧ (R).Before z y ∧ ((R).Still z ↔ E) := by
  classical
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  have r := ((start_mono _).iterate (n+2)).lt_iff_lt.mp l
  have g := (still_scale _ _).mp d
  let u := combine 1 a one
  let v := combine 1 a two
  have w : two < s 1 := (two_low M).trans (seed_strictMono M (by decide))
  have fu : (R).Still u := (still_pair g).mpr (still_one M)
  have fv : (R).Still v := (still_pair g).mpr (still_two M)
  have t : StrictMono (scale^[n+1]) := (start_mono 1).iterate (n+1)
  have au : scale^[n+2] a < scale^[n+1] u := t (within _ _ (Unary.next _).1)
  have uv : scale^[n+1] u < scale^[n+1] v := t (within _ _ (Unary.next _).1)
  have vb : scale^[n+1] v < scale^[n+2] b := t (step r w _)
  have hu := (still_scale (n+1) _).mpr fu
  have hv := (still_scale (n+1) _).mpr fv
  by_cases e : E
  · refine ⟨_,au,uv.trans vb,⟨Multiple.weaken ⟨_,rfl⟩,fun h => (h hu).elim⟩,
      Space.base hu,((laws M).left hu).mpr (uv.trans vb),iff_of_true hu e⟩
  let z := scale^[n] (combine 1 u (nxt (s 0)))
  let z₀ := scale^[n] (combine 1 u (s 0))
  have m : StrictMono (scale^[n]) := (start_mono 1).iterate n
  have uz : scale^[n+1] u < z₀ := m (within _ _ (below M 0))
  have zz : z₀ < z := m (within _ _ (Unary.next _).1)
  have zv : z < scale^[n+1] v :=
    m (step (show u < v from within _ _ (Unary.next _).1) (next_low M) _)
  have u₀ : (R).Same z₀ z := same_scale n (same_pair fu (companions M))
  exact ⟨z,au.trans (uz.trans zz),zv.trans vb,
    ⟨⟨_,rfl⟩,fun _ => ⟨z₀,⟨_,rfl⟩,zz,u₀⟩⟩,
    fun _ _ => ⟨_,Multiple.weaken ⟨_,rfl⟩,hv,zv,vb⟩,
    (((laws M).right hv).mpr zv).mono le_rfl vb.le,
    iff_of_false ((laws M).different u₀ zz).2 e⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.inside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.fresh
