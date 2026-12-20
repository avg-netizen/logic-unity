import LogicUnity.CrossRepo.JointPinsCardinalUnarySigned

/-!
# A sharp obstruction requiring only one-slot points

For any missing index, a cofinal family of unary terms at the
previous slot already rules out an increasing left inverse.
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

theorem old_single (h : x < s 1) : Single x := by
  rcases lt_or_ge x (s 0) with m|m
  · exact Single.old m
  exact Band.single ⟨m,h⟩

theorem line_low (h : x < s 1) (i : ℕ) : line i x < s (i+1) := by
  rcases lt_or_ge x (s 0) with m|m
  · rw [line,shift_fix_lt_seed _ _ _ 0 (by omega) m]
    exact m.trans_le ((seed_strictMono M).monotone (Nat.zero_le _))
  exact (Band.line ⟨m,h⟩ i).2

theorem line_shift (h : x < s 1) (i : ℕ) (a : StrictMono p) :
    shift M _ a (line i x) = line (p i) x := by
  rcases lt_or_ge x (s 0) with m|m
  · unfold line
    rw [shift_fix_lt_seed _ _ (inc i) 0 (by omega) m,
      shift_fix_lt_seed _ _ a 0 (by omega) m,shift_fix_lt_seed _ _ _ 0 (by omega) m]
  exact reindex ⟨m,h⟩ i a

variable (a : StrictMono p)
local notation "P" => shift M _ a

theorem failure (l : p i+1 < p (i+1)) :
    ∃ F : Set I, #F ≤ δ ∧ (∀ x ∈ F, Single x) ∧
      ¬∃ f, Function.LeftInverse f P ∧ StrictMonoOn f F := by
  obtain ⟨A,w,h⟩ := Order.exists_cof_eq (Set.Iio (s 1))
  let R (z : A) := P (line i z.val.val)
  let x := s (p i+1)
  let y := P (s (i+1))
  let F := insert x (insert y (Set.range R))
  have h' : ℵ₀ ≤ δ := (First.lower M).le
  have ins {T : Set I} (u : #T ≤ δ) (z : I) : #(insert z T : Set I) ≤ δ :=
    mk_insert_le.trans (add_le_of_le h' u (one_le_aleph0.trans h'))
  have b : x < y := (seed_strictMono M l).trans_eq (shift_seed M _ a _).symm
  refine ⟨F,ins (ins (mk_range_le.trans_eq h) _) _,?_,?_⟩
  · rintro _ (rfl|rfl|⟨z,rfl⟩)
    · exact Single.seed _ _
    · exact (Single.shift a).mpr (Single.seed _ _)
    exact (Single.shift a).mpr ((Single.shift (inc i)).mpr (old_single z.val.property))
  rintro ⟨f,k,d⟩
  have t : f x < s (i+1) :=
    (d (Set.mem_insert _ _) (.inr (.inl rfl)) b).trans_eq (k _)
  obtain ⟨g,e,_⟩ := unaryAt_cofinal_below_nextSeed M i t
  obtain ⟨u,m,j⟩ := w ⟨unaryAt M 0 g,unaryAt_lt_nextSeed M _ _⟩
  let z : A := ⟨u,m⟩
  have low : R z < x := by
    unfold R
    rw [line_shift z.val.property]
    exact line_low z.val.property _
  have old : line i z.val.val < f x :=
    (k _).symm.trans_lt (d (.inr (.inr (Set.mem_range_self z))) (.inl rfl) low)
  rw [←line_unary] at e
  exact e.not_ge (((strict i).monotone (show unaryAt M 0 g ≤ z.val.val from j)).trans old.le)

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.old_single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.line_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.failure
