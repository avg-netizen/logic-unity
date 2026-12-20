import LogicUnity.CrossRepo.JointPinsCardinalUnaryTotal

/-!
# Least upper unary value for a binary term

At a fixed last slot, each genuinely two-slot term determines
a nontrivial cut through the one-slot values. The lower section
of that cut has a strictly increasing sequence indexed by the
measured order. The same sequence can be used for every term
with that upper bound.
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
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

structure Cap (z t : I) : Prop where
  band : Band 0 z
  input : Band 1 t
  le : t ≤ up M z
  below : ∀ y < z, up M y < t

structure Gap (z t : I) : Prop extends Cap z t where
  lt : t < up M z

theorem front (v : Band 1 t) : ∃ z, Cap z t := by
  let S := {u | t ≤ up M u}
  have m : s 1 ∈ S := v.2.le.trans_eq (shift_seed M _ succ_strict 1).symm
  let z := wellFounded_lt.min S ⟨_,m⟩
  have b : t ≤ up M z := wellFounded_lt.min_mem S _
  have u : z ≤ s 1 := le_of_not_gt (wellFounded_lt.not_lt_min S m)
  have k : s 0 ≤ z :=
    (shift_strictMono M _ succ_strict).le_iff_le.mp ((shift_seed M _ succ_strict 0).trans_le
      (v.1.trans b))
  refine ⟨z,⟨k,u.lt_of_ne ?_⟩,v,b,fun x l => lt_of_not_ge fun h =>
    wellFounded_lt.not_lt_min S h l⟩
  intro w
  obtain ⟨f,a,_⟩ := unaryAt_cofinal_below_nextSeed M 1 v.2
  have d : unaryAt M 0 f ∈ S :=
    a.le.trans_eq (shift_unaryAt M _ succ_strict 0 f).symm
  exact wellFounded_lt.not_lt_min S d ((unaryAt_lt_nextSeed M _ _).trans_eq w.symm)

theorem Cap.unique (u : Cap z t) (v : Cap y t) : z = y :=
  le_antisymm (le_of_not_gt fun h => (u.below y h).not_ge v.le)
    (le_of_not_gt fun h => (v.below z h).not_ge u.le)

theorem Gap.high (v : Gap z t) : s 0 < z :=
  (shift_strictMono M _ succ_strict).lt_iff_lt.mp
    ((shift_seed M _ succ_strict _).trans_le v.input.1 |>.trans_lt v.lt)

theorem Gap.limit (v : Gap z t) :
    ∃ f : Ω → I, StrictMono f ∧ (∀ a, f a < z) ∧ ∀ x < z, ∃ a, x < f a := by
  let D := {a | slice t a < z}
  have l : D ∈ M.U := lt_up.mp v.lt
  let A (a : Ω) := {b | a ∈ D → slice t a < slice t b}
  have k (a) : A a ∈ M.U := by
    by_cases h : a ∈ D
    · exact Filter.mem_of_superset (up_lt.mp (v.below (slice t a) h)) fun _ r _ => r
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ m => (h m).elim
  obtain ⟨w⟩ := Ground.enumerate (M:=M) (M.U.inter_mem l (M.diag A k))
  refine ⟨fun a => slice t (w a).val,fun a b h =>
    (w b).property.2 _ (w.strictMono h) (w a).property.1,
    fun a => (w a).property.1,?_⟩
  intro x h
  obtain ⟨a,u,r⟩ := M.U.nonempty_of_mem
    (M.U.inter_mem (M.U.inter_mem l (M.diag A k)) (up_lt.mp (v.below _ h)))
  obtain ⟨b,e⟩ := w.surjective ⟨a,u⟩
  exact ⟨b,by change x < slice t (w b).val; rw [e]; exact r⟩

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Cap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.front
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Cap.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.limit
