import LogicUnity.CrossRepo.JointPinsCardinalAnyInverse

/-!
# The action on interval indices

Divide by the first moved seed. The induced shift on the quotient
is the original shift followed by a change of interval length. Every
positive index moves, and every positive iterate of a successor
has a lower side of high cofinality.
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

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a b d t : IterUlt M} {k m : ℕ}

structure Action (n : ℕ) (q : ℕ → ℕ) : Prop extends Blocks q where
  fixed : ∀ i < n, q i = i
  moves : n < q n

namespace Action
variable (v : Action n q)
local notation "Q" => shift M q v.mono

include v in
theorem positive : 0 < n := by
  have h := v.moves
  by_contra! e
  rw [show n = 0 from Nat.eq_zero_of_le_zero e,v.zero] at h
  exact lt_irrefl _ h

include v in
theorem rising : StrictMono (fun j => q^[j] n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact (v.mono.iterate j) v.moves

noncomputable def act (x : I) := start (q n) (Q x)

theorem strict : StrictMono (v.act (M:=M)) :=
  fun _ _ l => start_mono _ (shift_strictMono M _ v.mono l)

theorem iter (x : I) (j : ℕ) :
    v.act^[j+1] x = start (q^[j+1] n) (Q^[j+1] x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,act,shift_start]
    have l : q n < q (q^[j+1] n) := v.mono (v.rising (Nat.zero_lt_succ _))
    rw [absorb l,Function.iterate_succ_apply' q (j+1),Function.iterate_succ_apply' Q (j+1)]

theorem large (m : O < x) (j : ℕ) : s (q^[j+1] n) ≤ v.act^[j+1] x := by
  rw [v.iter]
  have a : O < Q^[j+1] x := m.trans_le ((shift_strictMono M _ v.mono).iterate _).le_apply
  refine le_of_not_gt fun h => ?_
  exact (step a h O).not_ge (within _ _).le_apply

theorem all (m : O < x) : x < v.act x := by
  refine lt_of_le_of_ne v.strict.le_apply fun e => ?_
  obtain ⟨j,k⟩ := RealizePair.seed_cofinal M x
  have a := v.large m j
  rw [Function.iterate_fixed e.symm] at a
  exact k.not_ge (((seed_strictMono M).monotone
    ((Nat.le_succ _).trans (v.rising.id_le _))).trans a)

theorem high (h : Next x y) : High v.act y := by
  have a (i : ℕ) : Next (Q^[i] x) (Q^[i] y) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' Q _ y]
      exact ih.shift v.toBlocks
  intro i
  rw [v.iter]
  exact (a _).wide ((Nat.zero_lt_succ i).trans_le (v.rising.id_le _))

theorem recover (x : I) :
    Q x = combine n (v.act (first n x)) (last n x) := by
  have u := nest v.moves (below M (q n)) (small n x) (Q (first n x))
  have k (a : I) : a < s n → combine n O a = a := by
    apply WellFounded.induction wellFounded_lt a
    intro t ih l
    refine le_antisymm (le_of_not_gt fun u => ?_) (within _ _).le_apply
    have d := AnySlot.recover n t
    rcases (least (first n t)).eq_or_lt with e|e
    · rw [←e] at d
      have b := (within _ _).lt_iff_lt.mp (d.trans_lt u)
      exact b.ne ((ih _ b (small _ _)).symm.trans d)
    exact u.asymm ((step e l _).trans_eq d)
  rw [k _ (small n x)] at u
  refine Eq.trans ?_ u.symm
  have d := shift_combine v.mono n (first n x) (last n x)
  rw [AnySlot.recover,shift_fix_lt_seed _ _ _ n v.fixed (small _ _)] at d
  exact d

end Action
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Action.rising
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Action.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Action.iter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Action.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Action.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Action.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Action.recover
