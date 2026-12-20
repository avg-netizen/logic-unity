import LogicUnity.CrossRepo.JointPinsCardinalUnarySeparated

/-!
# Inverting a placement on all its one-slot points

The formula respects every reindexing symmetry of the placement at
once. Neither this property nor the left inverse property depends
on the cardinal bound.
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

namespace Placement
variable (v : Full.Placement p e) (B : Columns.Tails Ω) (g : Ω → Ω)
local notation "P" => shift M _ v.blocks.mono

open Classical in
noncomputable def move (x : I) :=
  if x < s 0 then x
  else if Single x then point B g (e (top x)) (origin x)
  else if h : x ∈ Set.range P then h.choose else x

theorem low (d : x < s 0) : move v B g x = x := if_pos d

theorem on_line (a : Band 0 x) (i : ℕ) : move v B g (line i x) = point B g (e i) x := by
  rw [move,if_neg (a.line i).high.not_gt,if_pos (show Single (line i x) from (Single.shift (inc i)).mpr a.single),
    (a.line i).top_eq,origin_line a]

theorem at_seed (i : ℕ) : move v B g (s i) = trim g (e i) := by
  rw [←line_seed,on_line v B g (seed_band _ _),first_point]

theorem back : Function.LeftInverse (move v B g) P := by
  intro x
  by_cases t : Single x
  · rcases t.classify with l|⟨i,z,d,rfl⟩
    · rw [shift_fix_lt_seed _ _ _ 0 (by omega) l,low v B g l]
    rw [reindex d _ v.blocks.mono,on_line _ _ _ d,v.axis,seed_point]
  have k : ¬ Single (P x) := fun r => t ((Single.shift v.blocks.mono).mp r)
  have u : P x ∈ Set.range P := Set.mem_range_self _
  rw [move,if_neg (fun l => k (Single.old l)),if_neg k,dif_pos u]
  exact (shift_strictMono M _ v.blocks.mono).injective u.choose_spec

theorem commutes (a : StrictMono q) (b : StrictMono r)
    (l : ∀ i, e (q i) = shift M _ b (e i)) (m : Single x) :
    move v B g (shift M _ a x) = shift M _ b (move v B g x) := by
  rcases m.classify with h|⟨i,z,d,rfl⟩
  · rw [shift_fix_lt_seed _ _ _ 0 (by omega) h,low v B g h,
      shift_fix_lt_seed _ _ _ 0 (by omega) h]
  rw [reindex d _ a,on_line v B g d,on_line v B g d]
  exact relabel v B g a b l d _

end Placement
end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Placement.on_line
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Placement.at_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Placement.back
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Placement.commutes
