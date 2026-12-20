import LogicUnity.CrossRepo.JointPinsCardinalUnaryThreshold

/-!
# Small shift domains for one-slot parameters

Adjoin the seeds, all forward shifts, their partial inverses,
the least point and immediate successors. These operations suffice
to replace all unused positions in a tuple by labels in the domain.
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

variable {A : Atlas M H} {C : Atlas.Code A}
variable {X Y D Z T : Set (IterUlt M)} {w : ℕ → IterUlt M} {S : Set ℕ}
local notation "O" => AnySlot.zero M

structure Domain (D : Set I) : Prop where
  seeds : Expansion.Basis D
  maps : ∀ {p : ℕ → ℕ} (a : StrictMono p), Set.MapsTo (shift M _ a) D D
  reflects : ∀ {p : ℕ → ℕ} (a : StrictMono p) x, shift M _ a x ∈ D → x ∈ D

noncomputable def succ (x : I) := (AnySlot.succ x).choose

theorem next (x : I) : AnySlot.Next x (succ x) := (AnySlot.succ x).choose_spec

structure Filled (D : Set I) : Prop extends Domain D where
  first : O ∈ D
  step : ∀ x ∈ D, succ x ∈ D

theorem succ_shift (a : StrictMono p) (x : I) :
    shift M _ a (succ x) = succ (shift M _ a x) := by
  have d := next (shift M _ a x)
  refine le_antisymm (le_of_not_gt fun l => ?_) (le_of_not_gt fun l =>
    (shift_strictMono M _ a (next x).1).not_ge (d.2 _ l))
  let φ := Fm.ex (.and (.lt 1 0) (.lt 0 2))
  let v := push x (fun _ => succ x)
  have t := (sat_shift a φ v).mp ⟨_,d.1,l⟩
  obtain ⟨y,m,u⟩ := t
  exact (show x < y from m).not_ge ((next x).2 _ u)

theorem Single.succ (h : Single x) : Single (Unary.succ x) := by
  have v : slots (Unary.succ x) ⊆ slots x := by
    intro i a
    by_contra k
    refine ((Expansion.absent _ _).mpr ?_) a
    exact (succ_shift (skipAt_mono (i+1)) x).trans
      ((congrArg Unary.succ ((Expansion.absent _ i).mp k)).trans (succ_shift (skipAt_mono i) x).symm)
  exact fun _ m _ l => h _ (v m) _ (v l)

theorem fill (l : ℵ₀ ≤ c) (b : #F ≤ c) (u : ∀ x ∈ F, Single x) :
    ∃ D : Set I, F ⊆ D ∧ #D ≤ c ∧ Filled D ∧ ∀ x ∈ D, Single x := by
  let op : ULift.{u} (ℕ ⊕ List ℕ) ⊕ ULift.{u} (List ℕ) ⊕ ULift.{u} Unit →
      List I → List I → List I → List I :=
    Sum.elim (seedOp M) (Sum.elim (fun w L _ _ => L.map (PairSlots.retract M w.down))
      (fun _ L _ _ => L.map succ))
  have t : #(insert O F : Set I) ≤ c := mk_insert_le.trans (add_le_of_le l b (one_le_aleph0.trans l))
  obtain ⟨P,e,m,k⟩ := small_hull l (mk_le_aleph0.trans l) op t
  let D := {x ∈ P | Single x}
  refine ⟨D,fun _ h => ⟨e (.inr h),u _ h⟩,
    (mk_le_mk_of_subset (show D ⊆ P from fun _ h => h.1)).trans m,
    ⟨⟨?_,?_,?_⟩,⟨e (.inl rfl),Single.old (AnySlot.below M 0)⟩,?_⟩,fun _ h => h.2⟩
  · intro n
    exact ⟨k (.inl ⟨.inl n⟩) [] [] [] (by simp) (by simp) (by simp) _ List.mem_cons_self,
      Single.seed _ _⟩
  · intro p a x h
    refine ⟨?_,(Single.shift a).mpr h.2⟩
    apply k (.inl ⟨.inr (Blocks.word x p)⟩) [x] [] [] (by simpa using h.1) (by simp) (by simp)
    simp [op,seedOp,Blocks.read_shift x a]
  · intro p a x h
    refine ⟨?_,(Single.shift a).mp h.2⟩
    apply k (.inr (.inl ⟨Blocks.word x p⟩)) [shift M _ a x] [] []
      (by simpa using h.1) (by simp) (by simp)
    simp [op,PairSlots.retract_word x a]
  intro x h
  exact ⟨k (.inr (.inr ⟨()⟩)) [x] [] [] (by simpa using h.1) (by simp) (by simp)
    _ List.mem_cons_self,h.2.succ⟩

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Filled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.succ_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Single.succ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.fill
