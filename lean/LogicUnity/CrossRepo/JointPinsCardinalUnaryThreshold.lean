import LogicUnity.CrossRepo.JointPinsCardinalUnaryFailure

/-!
# Exact simultaneous profile threshold for one-slot input

At every cardinal the bare order condition and the full signed
condition agree. For a proper placement their common threshold
is precisely the cofinality of the first seed gap.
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

namespace Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


variable {a b d t : IterUlt M} {k m : ℕ}

open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable (v : Full.Placement p e)

theorem identity (h : p = id) (F : Set I) : OrderCopy v F id ∧ DiagramOn F id := by
  have k : e = s := funext fun i => by simpa [h] using v.axis i
  subst p
  refine ⟨⟨strictMono_id.strictMonoOn _,fun x => ?_,?_,?_⟩,
    ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
  · rw [shift_id];rfl
  · rw [k]
    exact Profile.identity s
  intro q r a b l x _
  have d : q = r := by
    funext i
    apply (seed_strictMono M).injective
    rw [k] at l
    exact (l i).trans (shift_seed _ _ _ _)
  subst r
  rfl

theorem lower_iff :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Single x) →
      ∃ f, Function.LeftInverse f (shift M _ v.blocks.mono) ∧ StrictMonoOn f F) ↔
    p = id ∨ c < δ := by
  constructor
  · intro h
    by_cases m : c < δ
    · exact Or.inr m
    left
    funext i
    induction i with
    | zero => exact v.blocks.zero
    | succ i ih =>
      have k : ¬ p i+1 < p (i+1) := by
        intro e
        obtain ⟨F,b,u,g⟩ := failure (M:=M) v.blocks.mono e
        exact g (h F (b.trans (le_of_not_gt m)) u)
      exact (le_antisymm (le_of_not_gt k) (v.blocks.mono (Nat.lt_succ_self i))).trans
        (congrArg Nat.succ ih)
  rintro (e|e) F b u
  · have z := (identity v e F).1
    exact ⟨_,z.inverse,z.mono⟩
  obtain ⟨f,z⟩ := Placement.exists_copy v (b.trans_lt e) u
  exact ⟨f,z.inverse,z.mono⟩

theorem exact :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Single x) →
      ∃ f, OrderCopy v F f ∧ DiagramOn F f) ↔
    p = id ∨ c < δ := by
  constructor
  · intro h
    apply (lower_iff v).mp
    intro F b u
    obtain ⟨f,k,_⟩ := h F b u
    exact ⟨_,k.inverse,k.mono⟩
  rintro (e|e) F b u
  · exact ⟨_,identity v e F⟩
  exact signed v (b.trans_lt e) u

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.identity
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.lower_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.exact
