import LogicUnity.CrossRepo.JointPinsCardinalFirstBuffer

/-!
# Reading the two sides of the first shift

Writing P for the prescribed embedding and Q for the shift on
the source, the desired law is QP = P up. A comparison between P
and Q becomes an ordinary comparison with P after one slice.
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


structure Axis (p q : ℕ → ℕ) : Prop extends Blocks p where
  inc : StrictMono q
  next : ∀ i, q (p i) = p (i+1)


namespace Axis
variable (v : Axis p q)
local notation "P" => shift M p v.mono
local notation "Q" => shift M q v.inc


theorem commute (x : I) : Q (P x) = P (R x) := by
  rw [←shift_comp,up,←shift_comp]
  have e : q ∘ p = p ∘ (fun i => i+1) := funext v.next
  exact (RealizePair.slot_agree _ _ _).mpr fun i _ => congrFun e i

include v in
theorem positive (i : ℕ) : i < q i := by
  induction i with
  | zero =>
    have a := v.next 0
    rw [v.zero] at a
    exact (v.mono.id_le 1).trans_eq a.symm
  | succ i ih =>
    exact (Nat.succ_le_of_lt ih).trans_lt (v.inc (Nat.lt_succ_self i))

include v in
theorem tail_index : ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ i, q i = r i + 1 := by
  refine ⟨fun i => q i - 1,fun i j h => ?_,fun i => ?_⟩
  · have a := v.positive i
    have b := v.inc h
    dsimp
    omega
  have a := v.positive i
  dsimp
  omega

theorem slice_P (h : StrictMono r) (e : ∀ i, q i = r i+1) (x : I) :
    {a | slice (P x) a = shift M _ h (P (slice x a))} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (val_shift v.mono x)) fun a k => ?_
  simp only [Set.mem_setOf_eq] at k ⊢
  rw [←shift_comp]
  apply (eq_iff_ae _ _).mpr
  have b := ae_comp (h.comp v.mono) (val_slice x a)
  refine (((k.inter (val_slice (P x) a)).inter b).inter
    (val_shift (h.comp v.mono) (slice x a))).mono ?_
  rintro w ⟨⟨⟨d,u⟩,l⟩,f⟩
  have j : push a w ∘ p = push a (w ∘ (r ∘ p)) := by
    funext i
    cases i with
    | zero => rw [Function.comp_apply,v.zero]; rfl
    | succ i => rw [Function.comp_apply,←v.next,e]; rfl
  exact (Eq.trans u d).trans ((congrArg (val x) j).trans (Eq.trans f l).symm)

theorem slice_Q (h : StrictMono r) (e : ∀ i, q i = r i+1) (x : I) :
    {a | slice (Q x) a = shift M _ h x} ∈ M.U := by
  have j : Q x = R (shift M _ h x) := by
    rw [up,←shift_comp]
    exact (RealizePair.slot_agree _ _ _).mpr fun i _ => e i
  rw [j]
  exact slice_up _

theorem read (e : P x < Q y) : {a | P (slice x a) < y} ∈ M.U := by
  obtain ⟨r,h,t⟩ := v.tail_index
  refine Filter.mem_of_superset (M.U.inter_mem
    (M.U.inter_mem (v.slice_P h t x) (v.slice_Q h t y)) (slice_lt e)) ?_
  rintro a ⟨⟨j,k⟩,m⟩
  exact (shift_strictMono M _ h).lt_iff_lt.mp
    ((Eq.symm j).trans_lt (lt_of_lt_of_eq m k))

theorem preimage (e : Q y ∈ Set.range P) : y ∈ Set.range P := by
  obtain ⟨x,j⟩ := e
  obtain ⟨r,h,t⟩ := v.tail_index
  obtain ⟨a,l,u⟩ := M.U.nonempty_of_mem (M.U.inter_mem (v.slice_P h t x) (v.slice_Q h t y))
  exact ⟨slice x a,(shift_strictMono M _ h).injective
    ((Eq.symm l).trans ((congrArg (fun z => slice z a) j).trans u))⟩

end Axis
end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.positive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.tail_index
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.slice_P
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.slice_Q
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.preimage
