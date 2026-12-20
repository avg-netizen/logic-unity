import LogicUnity.CrossRepo.JointPinsCardinalFamilyScale

/-!
# Recursion and cofinality for arbitrary supports

The level-zero problem asks for signed retractions on a family of
finite pieces. The same covering recursion as for varying unary
tests computes the full thresholds. In particular cofinality κ
forces a strict increase, with no restriction on the support.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
open Traces.Layer (On number)

variable {n : ℕ} {A : Set (Finset (IterUlt M))}

def Cover (M : NormalMeasure Ω) : ℕ → Set (Finset (IterUlt M)) → Prop
  | 0, A => ∃ f : IterUlt M → IterUlt M, Function.LeftInverse f (kShift M) ∧
      ∀ B ∈ A, DiagramOn (B : Set (IterUlt M)) f
  | n+1, A => ∃ B : Ω → Set (Finset (IterUlt M)), (∀ a, Cover M n (B a)) ∧
      ∀ X ∈ A, {a | X ∈ B a} ∈ M.U

theorem cover_iff : Cover M n A ↔ Fits n A := by
  induction n generalizing A with
  | zero =>
    have e : Direct.advance M 0 = id := funext (shift_id M)
    simp only [Cover,Fits,e,Function.LeftInverse,id_eq]
  | succ n ih => simp only [Cover,next_iff,ih]

theorem first_family (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ A : Set (Finset (IterUlt M)), #A = c ∧ ¬ Fits n A} (size M n) := by
  have low (A : Set (Finset (IterUlt M))) (r : ¬ Fits n A) : size M n ≤ #A := by
    by_contra! h
    obtain ⟨F,b,t⟩ := fails_on (le_max_left _ _) (le_max_right ℵ₀ _) r
    exact (b.trans_lt (max_lt (large M n) h)).not_ge ((least M n).2 ⟨F,rfl,t⟩)
  obtain ⟨F,e,t⟩ := (least M n).1
  have r : ¬ Fits n (pieces F) := mt pieces_iff.mp t
  refine ⟨⟨_,le_antisymm (pieces_bound (large M n).le e.le) (low _ r),r⟩,?_⟩
  rintro _ ⟨B,rfl,h⟩
  exact low _ h

theorem first_cover (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ A : Set (Finset (IterUlt M)), #A = c ∧ ¬ Cover M n A} (size M n) := by
  simpa only [cover_iff] using first_family M n

theorem signed_cover (M : NormalMeasure Ω) :
    IsLeast {c | ∃ A : Set (Finset (IterUlt M)), #A = c ∧ ¬ Cover M 2 A} (threshold M) := by
  rw [←original]
  exact first_cover M 2

theorem fits_small (h : #A < size M n) : Fits n A := by
  by_contra r
  exact h.not_ge ((first_family M n).2 ⟨A,rfl,r⟩)

theorem next (h : Fits n A) : Fits (n+1) A :=
  next_iff.mpr ⟨fun _ => A,fun _ => h,fun _ m =>
    Filter.mem_of_superset Filter.univ_mem fun _ _ => m⟩

theorem mono (M : NormalMeasure Ω) : Monotone (size M) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  obtain ⟨A,e,t⟩ := (first_family M (n+1)).1
  exact (first_family M n).2 ⟨A,e,mt next t⟩

theorem strict_of_cof (M : NormalMeasure Ω) (n : ℕ)
    (h : (size M n).ord.cof = #Ω) : size M n < size M (n+1) := by
  refine lt_of_le_of_ne (mono M (Nat.le_succ n)) fun e => ?_
  obtain ⟨A,d,r⟩ := (first_family M (n+1)).1
  have t := d.trans e.symm
  obtain ⟨B,w,v⟩ := union_cardinal (M:=M) (F:=A) (by rw [t,h])
  exact r (next_iff.mpr ⟨B,fun a => fits_small ((w a).2.trans_eq t),v⟩)

theorem signed_strict (M : NormalMeasure Ω) (h : (threshold M).ord.cof = #Ω) :
    threshold M < size M 3 := by
  rw [←original] at h ⊢
  exact strict_of_cof M 2 h

theorem earlier_piece (h : ¬ Fits (n+1) A) (i : A → Ω) :
    ∃ a, ¬ Fits n {X | ∃ x : A, x.val = X ∧ i x < a} := by
  let B (a) := {X | ∃ x : A, x.val = X ∧ i x < a}
  by_contra! v
  refine h (next_iff.mpr ⟨B,v,fun X m => ?_⟩)
  exact Filter.mem_of_superset (M.tail (i ⟨X,m⟩)) fun _ l => ⟨⟨X,m⟩,rfl,l⟩

end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.cover_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.first_family
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.first_cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.signed_cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.strict_of_cof
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.signed_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.earlier_piece
