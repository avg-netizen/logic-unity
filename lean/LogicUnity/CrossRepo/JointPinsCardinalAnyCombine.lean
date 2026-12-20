import LogicUnity.CrossRepo.JointPinsCardinalAnyDigits

/-!
# Intervals of a prescribed seed length

At each seed length the iterate is again the concatenation of
intervals of that length, indexed by the iterate. All these
presentations respect the original shifts.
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


noncomputable def zero (M : NormalMeasure Ω) := konst M (Digits.zero M)
local notation "O" => zero M

theorem least (x : I) : O ≤ x := by
  by_contra! e
  obtain ⟨w,l,d⟩ := (((lt_iff_ae _ _).mp e).inter (val_konst (M:=M) (Digits.zero M))).nonempty
  exact (l.trans_eq d).not_ge (Digits.least _ _)

variable (M) in
theorem below (n : ℕ) : O < s n :=
  (arity_le_lt_seed M (k:=0) (fun _ => Digits.zero M)).trans_le
    ((seed_strictMono M).monotone (Nat.zero_le _))

theorem shift_zero (a : StrictMono p) : shift M p a O = O :=
  shift_fix_lt_seed M _ _ 0 (by omega) (below M 0)

noncomputable def lift (f : Ω → Ω → Ω → Ω) (n : ℕ) (x y : I) :=
  ofFn M (max (n+1) (max (rep x).arity (rep y).arity)) (Digits.zero M)
    (fun w => f (w n) (val x w) (val y w))

theorem read (f : Ω → Ω → Ω → Ω) (n : ℕ) (x y : I) :
    AE M {w | val (lift f n x y) w = f (w n) (val x w) (val y w)} := by
  apply val_ofFn
  intro w t l
  rw [l n ((Nat.lt_succ_self _).trans_le (le_max_left _ _)),
    val_congr x (fun i h => l i (h.trans_le ((le_max_left _ _).trans (le_max_right _ _)))),
    val_congr y (fun i h => l i (h.trans_le ((le_max_right _ _).trans (le_max_right _ _))))]

noncomputable def combine (n : ℕ) (x y : I) := lift (Digits.put M) n x y

theorem split (n : ℕ) (x : I) : ∃ y z, z < s n ∧ combine n y z = x := by
  classical
  have e (a x : Ω) : ∃ y z, Digits.zero M < a → z < a ∧ Digits.put M a y z = x := by
    by_cases h : Digits.zero M < a
    · obtain ⟨u,t,k⟩ := Digits.onto M h x
      exact ⟨u,t,fun _ => k⟩
    exact ⟨x,x,fun m => (h m).elim⟩
  choose f g b using e
  let y := lift (fun a v _ => f a v) n x x
  let z := lift (fun a v _ => g a v) n x x
  have A : AE M {w | val z w < val (s n) w ∧ val (combine n y z) w = val x w} := by
    refine ((((read (Digits.put M) n y z).inter (val_seed n)).inter
      ((read (fun a v _ => f a v) n x x).inter (read (fun a v _ => g a v) n x x))).inter
      (((lt_iff_ae _ _).mp (below M n)).inter (val_konst (M:=M) (Digits.zero M)))).mono ?_
    rintro w ⟨⟨⟨u,d⟩,j,k⟩,l,r⟩
    obtain ⟨t,v⟩ := b (w n) (val x w) ((Eq.symm r).trans_lt (l.trans_eq d))
    exact ⟨k.trans_lt (t.trans_eq (Eq.symm d)),Eq.trans u
      ((congrArg₂ (Digits.put M (w n)) j k).trans v)⟩
  exact ⟨y,z,(lt_iff_ae _ _).mpr (A.mono fun _ h => h.1),
    (eq_iff_ae _ _).mpr (A.mono fun _ h => h.2)⟩

theorem shift_combine (a : StrictMono p) (n : ℕ) (x y : I) :
    shift M _ a (combine n x y) = combine (p n) (shift M _ a x) (shift M _ a y) := by
  apply (eq_iff_ae _ _).mpr
  refine ((((val_shift a (combine n x y)).inter (ae_comp a (read (Digits.put M) n x y))).inter
    ((val_shift a x).inter (val_shift a y))).inter
      (read (Digits.put M) (p n) (shift M _ a x) (shift M _ a y))).mono ?_
  rintro w ⟨⟨⟨l,u⟩,d,h⟩,k⟩
  exact (Eq.trans l u).trans (Eq.trans k (congrArg₂ (Digits.put M (w (p n))) d h)).symm

end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.shift_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.shift_combine
