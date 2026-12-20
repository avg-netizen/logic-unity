import LogicUnity.CrossRepo.JointPinsCardinalAnyCompare

/-!
# Nesting shorter intervals inside longer ones

A seed is closed under the arithmetic associated with each
earlier seed. Shorter intervals therefore tile each longer
interval without a remainder.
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

noncomputable def start (i : ℕ) (x : I) := combine i x O

theorem start_mono (i : ℕ) : StrictMono (start (M:=M) i) :=
  fun _ _ h => step h (below _ _) _

theorem start_le (i : ℕ) (x y : I) : start i x ≤ combine i x y :=
  (within i x).monotone (least _)

theorem first_le (i : ℕ) (x : I) : first i x ≤ x :=
  ((start_mono i).le_apply).trans ((start_le i _ (last i x)).trans_eq (recover i x))

theorem last_le (i : ℕ) (x : I) : last i x ≤ x :=
  (within i (first i x)).le_apply.trans_eq (recover i x)

theorem start_zero (i : ℕ) : start i O = O := by
  refine le_antisymm ?_ (least _)
  exact ((start_mono i).monotone (least (first i O))).trans
    ((start_le i _ _).trans_eq (recover i _))

theorem shift_start (h : StrictMono p) (i : ℕ) (x : I) :
    shift M _ h (start i x) = start (p i) (shift M _ h x) := by
  rw [start,shift_combine,shift_zero,start]

theorem closed (l : i < j) (a : x < s j) (b : y < s j) : combine i x y < s j := by
  obtain ⟨n,k⟩ := RealizePair.seed_cofinal M (combine i x y)
  let f (t : ℕ) := if t < j then t else n+t
  have g : StrictMono f := by
    intro a b h
    unfold f
    split_ifs <;> omega
  have e (t : ℕ) (h : t < j) : f t = t := if_pos h
  have u : shift M f g (combine i x y) = combine i x y := by
    rw [shift_combine,e i l,shift_fix_lt_seed _ _ _ _ e a,shift_fix_lt_seed _ _ _ _ e b]
  by_contra! d
  have w := (shift_strictMono M _ g).monotone d
  rw [u,shift_seed,show f j = n+j from if_neg (lt_irrefl _)] at w
  exact k.not_ge (((seed_strictMono M).monotone (Nat.le_add_right _ _)).trans w)

theorem rigid {f : I → I} (a : StrictMono f) (b : Function.Surjective f) (x : I) : f x = x := by
  apply WellFounded.induction wellFounded_lt x
  intro t ih
  obtain ⟨y,e⟩ := b t
  refine le_antisymm (le_of_not_gt fun u => ?_) a.le_apply
  have d : y < t := a.lt_iff_lt.mp (e.trans_lt u)
  exact d.ne ((ih y d).symm.trans e)

end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.start_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.first_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.last_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.start_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.shift_start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.rigid
