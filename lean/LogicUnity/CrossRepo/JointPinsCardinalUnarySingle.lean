import LogicUnity.CrossRepo.JointPinsCardinalUnaryBand

/-!
# Recognition of parameters and their behavior under shifts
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

def Single (x : I) := ∀ i ∈ slots x, ∀ j ∈ slots x, i = j

theorem Single.iff (x : I) : Single x ↔ (slots x).card ≤ 1 := Finset.card_le_one.symm

theorem Single.shift (a : StrictMono p) : Single (shift M _ a x) ↔ Single x := by
  rw [Single,slots_shift]
  constructor
  · intro h i l j k
    exact a.injective (h _ (Finset.mem_image_of_mem _ l) _ (Finset.mem_image_of_mem _ k))
  intro h i l j k
  obtain ⟨u,b,rfl⟩ := Finset.mem_image.mp l
  obtain ⟨v,w,rfl⟩ := Finset.mem_image.mp k
  exact congrArg _ (h _ b _ w)

theorem Band.slot (b : Band i x) : i ∈ slots x := by
  by_contra m
  refine b.1.not_gt ((slots_below _ _).mpr fun j l => ?_)
  have q := (slots_below _ _).mp b.2 j l
  exact (Nat.le_of_lt_succ q).lt_of_ne (fun e => m (e ▸ l))

theorem Band.single (a : Band 0 x) : Single x := by
  intro i l j k
  have r := (slots_below _ _).mp a.2 i l
  have u := (slots_below _ _).mp a.2 j k
  omega

theorem Single.decode (a : Single x) (u : Band i x) :
    ∃ z, Band 0 z ∧ line i z = x := by
  have h : x ∈ Set.range (line i) := by
    refine (range_iff (inc i) _).mpr fun j k => ⟨0,?_⟩
    exact a i u.slot j k
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,⟨(strict i).le_iff_le.mp ((line_seed i).trans_le u.1),?_⟩,rfl⟩
  apply (slots_below _ _).mpr
  intro j b
  have d := (slots_below _ _).mp u.2 (i+j) (by
    rw [line,slots_shift]
    exact Finset.mem_image_of_mem _ b)
  omega

theorem Single.old (a : x < s 0) : Single x := fun i m => (Nat.not_lt_zero i ((slots_below _ _).mp a i m)).elim

theorem Single.seed (M : NormalMeasure Ω) (i : ℕ) : Single (seed (M:=M) i) := by
  rw [Single.iff,slots_seed]
  simp

theorem Single.classify (a : Single x) : x < s 0 ∨ ∃ i z, Band 0 z ∧ line i z = x := by
  rcases lt_or_ge x (s 0) with h|h
  · exact Or.inl h
  exact Or.inr ⟨_,a.decode (at_top h)⟩

open Classical in
noncomputable def origin (x : I) :=
  if h : Single x ∧ s 0 ≤ x then (h.1.decode (at_top h.2)).choose else s 0

theorem origin_band (x : I) : Band 0 (origin x) := by
  unfold origin
  split
  · rename_i h
    exact (h.1.decode (at_top h.2)).choose_spec.1
  exact seed_band M 0

theorem origin_line (a : Band 0 x) (i : ℕ) : origin (line i x) = x := by
  have h : Single (line i x) ∧ s 0 ≤ line i x :=
    ⟨(Single.shift (inc i)).mpr a.single,(a.line i).high⟩
  rw [origin,dif_pos h]
  apply (strict i).injective
  have v := (h.1.decode (at_top h.2)).choose_spec.2
  exact (congrArg (fun n => line n ((h.1.decode (at_top h.2)).choose))
    (a.line i).top_eq.symm).trans v

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Single.iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Single.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Band.slot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Single.decode
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Single.classify
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.origin_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.origin_line
