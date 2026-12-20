import LogicUnity.CrossRepo.JointPinsCardinalAnyThreshold

/-!
# The first band as a parameter order

Every nonconstant point using at most one slot is a shifted copy
of a unique point in the first band. Keep this parameter when
moving the slot to another label.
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

def Band (i : ℕ) (x : I) := s i ≤ x ∧ x < s (i+1)

theorem Band.unique (a : Band i x) (b : Band j x) : i = j := by
  have l := (seed_strictMono M).lt_iff_lt.mp (a.1.trans_lt b.2)
  have k := (seed_strictMono M).lt_iff_lt.mp (b.1.trans_lt a.2)
  omega

theorem Band.earlier (a : Band i x) (b : Band j y) (l : i < j) : x < y :=
  a.2.trans_le (((seed_strictMono M).monotone l).trans b.1)

theorem Band.high (a : Band i x) : s 0 ≤ x :=
  ((seed_strictMono M).monotone (Nat.zero_le _)).trans a.1

theorem Band.shift (a : Band i x) (l : StrictMono p) :
    Band (p i) (shift M _ l x) := by
  refine ⟨(shift_seed M p l i).symm.trans_le ((shift_strictMono M p l).monotone a.1),?_⟩
  apply (slots_below _ _).mpr
  intro j m
  rw [slots_shift] at m
  obtain ⟨t,b,rfl⟩ := Finset.mem_image.mp m
  exact Nat.lt_succ_of_le (l.monotone (Nat.le_of_lt_succ ((slots_below _ _).mp a.2 t b)))

theorem exists_band (h : s 0 ≤ x) : ∃ i, Band i x := by
  obtain ⟨n,l⟩ := RealizePair.seed_cofinal M x
  induction n with
  | zero => exact (l.not_ge h).elim
  | succ n ih =>
    rcases lt_or_ge x (s n) with e|e
    · exact ih e
    exact ⟨n,e,l⟩

open Classical in
noncomputable def top (x : I) := if h : s 0 ≤ x then (exists_band h).choose else 0

theorem at_top (h : s 0 ≤ x) : Band (top x) x := by
  rw [top,dif_pos h]
  exact (exists_band h).choose_spec

theorem Band.top_eq (a : Band i x) : top x = i := (at_top a.high).unique a

theorem seed_band (M : NormalMeasure Ω) (i : ℕ) : Band i (seed (M:=M) i) :=
  ⟨le_rfl,seed_strictMono M (Nat.lt_succ_self _)⟩

theorem inc (i : ℕ) : StrictMono (fun j => i+j) := fun _ _ l => Nat.add_lt_add_left l _

noncomputable def line (i : ℕ) (x : I) := shift M _ (inc i) x

theorem strict (i : ℕ) : StrictMono (line (M:=M) i) := shift_strictMono _ _ _

theorem line_seed (i : ℕ) : line i (s 0) = s i := shift_seed M _ (inc i) _

theorem Band.line (a : Band 0 x) (i : ℕ) : Band i (Unary.line i x) := a.shift (inc i)

theorem reindex (a : Band 0 x) (i : ℕ) (h : StrictMono p) :
    shift M _ h (line i x) = line (p i) x := by
  rw [line,←shift_comp]
  apply (slot_agree _ _ _).mpr
  intro j m
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    ((slots_below _ _).mp a.2 j m))
  rfl

theorem line_unary (i : ℕ) (g : Ω → Ω) :
    line i (unaryAt M 0 g) = unaryAt M i g := shift_unaryAt _ _ _ _ _

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Band.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.exists_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.at_top
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.line_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.reindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.line_unary
