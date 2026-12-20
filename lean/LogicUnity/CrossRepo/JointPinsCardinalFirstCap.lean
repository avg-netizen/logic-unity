import LogicUnity.CrossRepo.JointPinsCardinalFirstFuture

/-!
# Bounds induced by the prescribed inverse

The first strict upper value gives a cut of high cofinality above a
missing point. Both this bound and its successors under the first
shift satisfy every required future inequality.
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

namespace First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

namespace Axis
variable (v : Axis p q)
local notation "P" => shift M p v.mono
local notation "Q" => shift M q v.inc


theorem first : P (s 0) = s 0 := by rw [shift_seed,v.zero]

theorem old (l : x < s 0) : P x = x :=
  shift_fix_lt_seed M _ v.mono 0 (by omega) l

theorem above (e : x ∉ Set.range P) : s 0 < x := by
  rcases lt_trichotomy x (s 0) with l|rfl|l
  · exact (e ⟨_,v.old l⟩).elim
  · exact (e ⟨_,v.first⟩).elim
  exact l

theorem moves (h : s 0 ≤ x) : x < Q x := by
  by_contra! l
  have w (i) : s i ≤ x := by
    induction i with
    | zero => exact h
    | succ i ih =>
      exact ((seed_strictMono M).monotone (v.positive i)).trans
        ((shift_seed M _ v.inc i).symm.trans_le (((shift_strictMono M _ v.inc).monotone ih).trans l))
  obtain ⟨i,k⟩ := RealizePair.seed_cofinal M x
  exact k.not_ge (w i)

theorem iterate (x : I) (n : ℕ) : Q^[n] (P x) = P (R^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,v.commute,Function.iterate_succ_apply']

def Future (F : Set I) (x y : I) : Prop :=
  ∀ n z, P z ∈ F → P z < Q^[n] x → z < R^[n] y

theorem future (h : x ≤ P y) : v.Future F x y := by
  intro n z _ l
  apply (shift_strictMono M _ v.mono).lt_iff_lt.mp
  rw [←v.iterate]
  exact l.trans_le (((shift_strictMono M _ v.inc).iterate n).monotone h)

theorem Future.next (h : v.Future F x y) : v.Future F (Q x) (R y) := by
  intro n z m e
  exact h (n+1) z m e

theorem Future.lower (h : v.Future F x y) (l : z ≤ x) : v.Future F z y :=
  fun n w m e => h n w m
    (e.trans_le (((shift_strictMono M _ v.inc).iterate n).monotone l))

theorem Future.buffer (m : Small F) (h : v.Future F x y)
    (a : Wide y) (d : Small G) (u : ∀ z ∈ G, z < y) :
    ∃ z < y, (∀ w ∈ G, w < z) ∧ Wide (R z) ∧ v.Future F x z := by
  let T (n : ℕ) := {z | P z ∈ F ∧ P z < Q^[n] x}
  have t (n) : Small (T n) := (m.preimage (shift_strictMono M _ v.mono)).sub (fun _ e => e.1)
  obtain ⟨z,l,b,k,q⟩ := a.future t (fun n z e => h _ _ e.1 e.2) d u
  exact ⟨z,l,b,k,fun n w r e => q n w ⟨r,e⟩⟩

theorem cap (e : x ∉ Set.range P) :
    ∃ y, x < P y ∧ (∀ z, z < y ↔ P z < x) ∧ Wide y := by
  let T := {z | x < P z}
  obtain ⟨i,k⟩ := RealizePair.seed_cofinal M x
  have t : T.Nonempty := ⟨s i,k.trans_le (shift_strictMono M _ v.mono).le_apply⟩
  let y := wellFounded_lt.min T t
  have m : x < P y := wellFounded_lt.min_mem T t
  have b (z) : z < y ↔ P z < x := by
    refine ⟨fun l => ?_,fun h => (shift_strictMono M _ v.mono).lt_iff_lt.mp (h.trans m)⟩
    exact (le_of_not_gt (fun h => wellFounded_lt.not_lt_min T h l)).lt_of_ne
      (fun q => e ⟨z,q⟩)
  refine ⟨y,m,b,?_⟩
  have j : Set.Iio y = {z | P z < x} := Set.ext b
  rw [Wide,j]
  exact cut v.toBlocks e

end Axis
end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.iterate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.future
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.Future.next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.Future.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.Future.buffer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.cap
