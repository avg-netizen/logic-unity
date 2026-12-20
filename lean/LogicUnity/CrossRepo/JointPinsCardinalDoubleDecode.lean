import LogicUnity.CrossRepo.JointPinsCardinalDoubleSource

/-!
# The exact range of the records

The nonconstant points represented by the records are precisely
those with at most two active slots.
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
variable {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

def Short (x : I) := (slots x).card ≤ 2

theorem short (h : Single x) : Short x := ((Single.iff _).mp h).trans (by decide)

theorem Short.shift (a : StrictMono p) : Short (shift M _ a x) ↔ Short x := by
  rw [Short,Short,slots_shift,Finset.card_image_of_injective _ a.injective]

theorem Short.two (a : Short x) (b : Band j x) (d : ¬ Single x) :
    ∃ i < j, ∀ k ∈ slots x, k = i ∨ k = j := by
  have v : (slots x \ {j}).card ≤ 1 := by
    rw [Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem b.slot]
    exact Nat.sub_le_iff_le_add.mpr a
  have h : ∃ i ∈ slots x, i ≠ j := by
    by_contra! m
    exact d (fun i u k w => (m i u).trans (m k w).symm)
  obtain ⟨i,u,m⟩ := h
  refine ⟨i,(Nat.le_of_lt_succ ((slots_below _ _).mp b.2 i u)).lt_of_ne m,?_⟩
  intro k l
  exact or_iff_not_imp_right.mpr fun w => Finset.card_le_one.mp v k
    (Finset.mem_sdiff.mpr ⟨l,by simpa using w⟩) i (Finset.mem_sdiff.mpr ⟨u,by simpa using m⟩)

theorem unpair (l : i < j) (k : Band j (pair l t)) : Band 1 t := by
  refine ⟨(shift_strictMono M _ (inc_pair l)).le_iff_le.mp
    ((shift_seed M _ (inc_pair l) 1).trans_le k.1),?_⟩
  apply (slots_below _ _).mpr
  intro n a
  have m := (slots_below _ _).mp k.2 (pick i j n) (by
    rw [pair,slots_shift]
    exact Finset.mem_image_of_mem _ a)
  exact (inc_pair l).lt_iff_lt.mp (show pick i j n < pick i j 2 from m)

theorem Short.decode (a : Short x) (w : s 0 ≤ x) :
    ∃ A : Label M ℕ, A.source = x := by
  by_cases d : Single x
  · obtain ⟨z,v,h⟩ := d.decode (at_top w)
    exact ⟨Label.single (top x) v,(Label.single_source _ _).trans h⟩
  obtain ⟨j,b⟩ := exists_band w
  obtain ⟨i,l,k⟩ := a.two b d
  have r : x ∈ Set.range (pair (M:=M) l) := by
    refine (range_iff (inc_pair l) _).mpr ?_
    intro n m
    rcases k _ m with rfl|rfl
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  obtain ⟨t,h⟩ := r
  change pair l t = x at h
  obtain ⟨z,v⟩ := front (unpair l (h.symm ▸ b))
  have m : t ≠ up M z := by
    rintro rfl
    rw [line_pair] at h
    exact d (h ▸ (Single.shift (inc j)).mpr v.band.single)
  let A : Label M ℕ := ⟨j,z,i,t,v,l.le,iff_of_false l.ne m⟩
  exact ⟨A,(dif_pos l).trans h⟩

theorem Label.short (A : Label M ℕ) : Short A.source := by
  rw [source]
  split
  · rw [pair,Short.shift]
    refine (Finset.card_le_card (show slots A.raw ⊆ Finset.range 2 from fun i h =>
      Finset.mem_range.mpr ((slots_below _ _).mp A.test.input.2 i h))).trans_eq (Finset.card_range _)
  rw [line,Short.shift]
  exact Double.short A.test.band.single

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Short
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.short
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Short.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Short.two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.unpair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Short.decode
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.short
