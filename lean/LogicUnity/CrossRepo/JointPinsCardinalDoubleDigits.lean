import LogicUnity.CrossRepo.JointPinsCardinalDoubleEarlier

/-!
# Ordinal pairing with a variable unary base

The radix may exceed the seed at the active coordinate. All
pairings formed below the next seed still stay below it.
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

noncomputable def mix (h : Ω → Ω) (i : ℕ) (x y : I) :=
  AnySlot.lift (fun a => AnySlot.Digits.put M (h a)) i x y

theorem mix_read (h : Ω → Ω) (i : ℕ) (x y : I) :
    AE M {v | val (mix h i x y) v =
      AnySlot.Digits.put M (h (v i)) (val x v) (val y v)} :=
  AnySlot.read (fun a => AnySlot.Digits.put M (h a)) i x y

theorem mix_shift (m : StrictMono p) (h : Ω → Ω) (i : ℕ) (x y : I) :
    shift M _ m (mix h i x y) = mix h (p i) (shift M _ m x) (shift M _ m y) := by
  apply (eq_iff_ae _ _).mpr
  refine ((((val_shift m (mix h i x y)).inter (ae_comp m (mix_read h i x y))).inter
    ((val_shift m x).inter (val_shift m y))).inter
      (mix_read h (p i) (shift M _ m x) (shift M _ m y))).mono ?_
  rintro w ⟨⟨⟨l,u⟩,d,v⟩,k⟩
  exact (Eq.trans l u).trans
    (Eq.trans k (congrArg₂ (AnySlot.Digits.put M (h (w (p i)))) d v)).symm

theorem mix_lt (f : x < y) (d : a < unaryAt M i h) (b : I) : mix h i x a < mix h i y b := by
  apply (lt_iff_ae _ _).mpr
  refine (((mix_read h i x a).inter (mix_read h i y b)).inter
    (((lt_iff_ae _ _).mp f).inter (((lt_iff_ae _ _).mp d).inter (unary_value M i h)))).mono ?_
  rintro w ⟨⟨u,v⟩,l,t,e⟩
  exact u.trans_lt ((AnySlot.Digits.step M l (t.trans_eq e) _).trans_eq (Eq.symm v))

theorem mix_mono (h : Ω → Ω) (i : ℕ) (x : I) : StrictMono (mix h i x) := by
  intro a b l
  apply (lt_iff_ae _ _).mpr
  refine (((mix_read h i x a).inter (mix_read h i x b)).inter ((lt_iff_ae _ _).mp l)).mono ?_
  rintro w ⟨⟨u,v⟩,m⟩
  exact u.trans_lt ((AnySlot.Digits.within M _ _ m).trans_eq (Eq.symm v))

theorem mix_closed (h : Ω → Ω) (l : i < j) (a : x < s j) (b : y < s j) : mix h i x y < s j := by
  obtain ⟨n,k⟩ := RealizePair.seed_cofinal M (mix h i x y)
  let f (t : ℕ) := if t < j then t else n+t
  have g : StrictMono f := by
    intro a b h
    unfold f
    split_ifs <;> omega
  have e (t : ℕ) (h : t < j) : f t = t := if_pos h
  have u : shift M f g (mix h i x y) = mix h i x y := by
    rw [mix_shift,e i l,shift_fix_lt_seed _ _ _ _ e a,shift_fix_lt_seed _ _ _ _ e b]
  by_contra! d
  have w := (shift_strictMono M _ g).monotone d
  rw [u,shift_seed,show f j = n+j from if_neg (lt_irrefl _)] at w
  exact k.not_ge (((seed_strictMono M).monotone (Nat.le_add_right _ _)).trans w)

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.mix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.mix_read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.mix_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.mix_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.mix_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.mix_closed
