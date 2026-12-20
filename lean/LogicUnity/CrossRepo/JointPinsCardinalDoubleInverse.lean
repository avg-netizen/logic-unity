import LogicUnity.CrossRepo.JointPinsCardinalDoubleRoom

/-!
# Exact recovery and agreement with the address symmetries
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

variable {ρ : IterUlt M → IterUlt M} {u w : IterUlt M}

namespace Placement
variable (v : Full.Placement p e) (B : Columns.Tails Ω) (g h : Ω → Ω) (ρ : IterUlt M → IterUlt M)
local notation "P" => shift M _ v.blocks.mono

open Classical in
noncomputable def move (x : I) :=
  if w : ∃ A : Label M ℕ, A.source = x then Label.land B g h ρ (w.choose.map v.mono)
  else if d : x ∈ Set.range P then d.choose else x

theorem record (A : Label M ℕ) :
    move v B g h ρ A.source = Label.land B g h ρ (A.map v.mono) := by
  have w : ∃ C : Label M ℕ, C.source = A.source := ⟨A,rfl⟩
  rw [move,dif_pos w,Label.source_inj w.choose_spec]

theorem invisible (k : ¬ ∃ A : Label M ℕ, A.source = x) (m : x ∈ Set.range P) :
    move v B g h ρ x = m.choose := by rw [move,dif_neg k,dif_pos m]

theorem low (m : x < s 0) : move v B g h ρ x = x := by
  have d : ¬ ∃ A : Label M ℕ, A.source = x := by
    rintro ⟨A,rfl⟩
    exact m.not_ge A.bound.high
  have u := shift_fix_lt_seed M _ v.blocks.mono 0 (by omega) m
  have k : x ∈ Set.range P := ⟨_,u⟩
  rw [invisible v B g h ρ d k]
  exact (shift_strictMono M _ v.blocks.mono).injective (k.choose_spec.trans u.symm)

theorem at_seed (i : ℕ) : move v B g h ρ (s i) = trim g (e i) := by
  let A := Label.single i (seed_band M 0)
  have d : A.source = s i := (Label.single_source i _).trans (line_seed _)
  rw [←d,record]
  exact Label.first_land (A:=A.map v.mono) (B:=B) (g:=g) (h:=h) (ρ:=ρ) rfl

theorem back : Function.LeftInverse (move v B g h ρ) P := by
  intro x
  rcases lt_or_ge x (s 0) with l|l
  · rw [shift_fix_lt_seed M _ v.blocks.mono 0 (by omega) l]
    exact low v B g h ρ l
  by_cases m : Short x
  · obtain ⟨A,rfl⟩ := m.decode l
    rw [Label.shift_source,record]
    have a : (A.map v.blocks.mono).map v.mono = A.map (seed_strictMono M) :=
      Label.ext (v.axis _) rfl (v.axis _) rfl
    rw [a,Label.seed_land]
  have d : ¬ ∃ A : Label M ℕ, A.source = P x := by
    rintro ⟨A,k⟩
    exact m ((Short.shift v.blocks.mono).mp (k ▸ A.short))
  have u : P x ∈ Set.range P := Set.mem_range_self _
  rw [invisible v B g h ρ d u]
  exact (shift_strictMono M _ _).injective u.choose_spec

end Placement
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.record
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.invisible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.at_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.back
