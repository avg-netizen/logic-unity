import LogicUnity.CrossRepo.JointPinsCardinalAnyCombine

/-!
# Order and recovery of the two coordinates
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

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a b d t : IterUlt M} {k m : ℕ}

theorem step (l : x < y) (h : a < s i) (b : I) :
    combine i x a < combine i y b := by
  apply (lt_iff_ae _ _).mpr
  refine (((read (Digits.put M) i x a).inter (read (Digits.put M) i y b)).inter
    (((lt_iff_ae _ _).mp l).inter (((lt_iff_ae _ _).mp h).inter (val_seed i)))).mono ?_
  rintro w ⟨⟨u,d⟩,v,t,e⟩
  exact u.trans_lt ((Digits.step M v (t.trans_eq e) _).trans_eq (Eq.symm d))

theorem within (i : ℕ) (x : I) : StrictMono (combine i x) := by
  intro a b h
  apply (lt_iff_ae _ _).mpr
  refine (((read (Digits.put M) i x a).inter (read (Digits.put M) i x b)).inter
    ((lt_iff_ae _ _).mp h)).mono ?_
  rintro w ⟨⟨u,d⟩,v⟩
  exact u.trans_lt ((Digits.within M _ _ v).trans_eq (Eq.symm d))

theorem lex (h : a < s i) (k : b < s i) :
    combine i x a < combine i y b ↔ x < y ∨ x = y ∧ a < b := by
  constructor
  · intro l
    rcases lt_trichotomy x y with e|rfl|e
    · exact Or.inl e
    · exact Or.inr ⟨rfl,(within i x).lt_iff_lt.mp l⟩
    exact (l.asymm (step e k _)).elim
  rintro (e|⟨rfl,e⟩)
  · exact step e h b
  exact within _ _ e

theorem unique (h : a < s i) (k : b < s i) (e : combine i x a = combine i y b) :
    x = y ∧ a = b := by
  have j := le_antisymm (le_of_not_gt (fun l => e.not_gt (step l k _)))
    (le_of_not_gt (fun l => e.not_lt (step l h _)))
  exact ⟨j,(within _ _).injective ((congrArg (fun w => combine i w a) j).symm.trans e)⟩

noncomputable def first (i : ℕ) (x : I) := (split i x).choose
noncomputable def last (i : ℕ) (x : I) := (split i x).choose_spec.choose

theorem small (i : ℕ) (x : I) : last i x < s i := (split i x).choose_spec.choose_spec.1

theorem recover (i : ℕ) (x : I) : combine i (first i x) (last i x) = x :=
  (split i x).choose_spec.choose_spec.2

theorem head (x : I) (h : a < s i) : first i (combine i x a) = x :=
  (unique (small _ _) h (recover _ _)).1

theorem tail (x : I) (h : a < s i) : last i (combine i x a) = a :=
  (unique (small _ _) h (recover _ _)).2

theorem shift_first (h : StrictMono p) (i : ℕ) (x : I) :
    first (p i) (shift M _ h x) = shift M _ h (first i x) := by
  have e : shift M _ h (last i x) < s (p i) := ((shift_strictMono M _ h) (small i x)).trans_eq
    (shift_seed M _ h i)
  exact (unique (small _ _) e (by rw [recover,←shift_combine,recover])).1

theorem shift_last (h : StrictMono p) (i : ℕ) (x : I) :
    last (p i) (shift M _ h x) = shift M _ h (last i x) := by
  have e : shift M _ h (last i x) < s (p i) := ((shift_strictMono M _ h) (small i x)).trans_eq
    (shift_seed M _ h i)
  exact (unique (small _ _) e (by rw [recover,←shift_combine,recover])).2

end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.within
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.lex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.recover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.shift_first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.shift_last
