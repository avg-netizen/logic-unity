import LogicUnity.CrossRepo.JointPinsCardinalAnySmooth

/-!
# Separating the first unused slot

The index sequence p need only start at zero. Before the first
moved slot of q, a gap after zero can be removed from both actions.
Once slot one is present, the common first coordinate can instead
be sliced off.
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

structure Preserves (n : ℕ) (p q : ℕ → ℕ) : Prop extends Blocks p where
  inc : StrictMono q
  fixed : ∀ i < p n, q i = i
  along : ∀ i, q (p i) = p (skipAt n i)

theorem skipSecond_range (e : i ≠ 1) : ∃ j, skipSecond j = i := by
  match i with
  | 0 => exact ⟨0,rfl⟩
  | 1 => exact (e rfl).elim
  | j+2 => exact ⟨j+1,rfl⟩

namespace Preserves

theorem start (v : Preserves 0 p q) : First.Axis p q :=
  ⟨v.toBlocks,v.inc,fun i => by rw [v.along];simp [skipAt]⟩

theorem moves (v : Preserves n p q) : p n < q (p n) := by
  rw [v.along,show skipAt n n = n+1 from if_neg (lt_irrefl _)]
  exact v.mono (Nat.lt_succ_self _)

variable (v : Preserves (n+1) p q)
include v

theorem positive : 0 < p (n+1) := (Nat.succ_pos n).trans_le (v.mono.id_le _)

theorem zero_q : q 0 = 0 := v.fixed _ v.positive

theorem action : Action (p (n+1)) q := ⟨⟨v.inc,v.zero_q⟩,v.fixed,v.moves⟩

theorem tail_case (e : p 1 = 1) : Preserves n (Later.tail p) (Later.tail q) := by
  refine ⟨⟨Later.tail_mono v.mono,by rw [Later.tail,e]⟩,Later.tail_mono v.inc,?_,?_⟩
  · intro i h
    unfold Later.tail at *
    rw [v.fixed _ (show i+1 < p (n+1) by omega)]
    omega
  intro i
  have d : Later.tail p i + 1 = p (i+1) := Nat.sub_add_cancel
    ((Nat.succ_pos _).trans_le (v.mono.id_le _))
  have k : skipAt (n+1) (i+1) = skipAt n i + 1 := by by_cases c : i < n <;> simp [skipAt,c]
  rw [Later.tail,d,v.along,k,Later.tail]

theorem reduce (e : 1 < p 1) :
    ∃ t r, Preserves (n+1) t r ∧ Comparison (t (n+1)) skipSecond q r ∧
      (∀ i, p i = skipSecond (t i)) ∧ t (n+1) < p (n+1) := by
  have h (i : ℕ) : p i ≠ 1 := by
    cases i with
    | zero => rw [v.zero];decide
    | succ i => exact (e.trans_le (v.mono.monotone (Nat.succ_pos i))).ne'
  have k : q 1 = 1 :=
    v.fixed _ (e.trans_le (v.mono.monotone (Nat.succ_pos n)))
  have g (i : ℕ) : q (skipSecond i) ≠ 1 := by
    intro d
    have a := v.inc.injective (d.trans k.symm)
    cases i <;> simp [skipSecond] at a
  choose t l using fun i => skipSecond_range (h i)
  choose r u using fun i => skipSecond_range (g i)
  have a : StrictMono t := fun i j d => skipSecond_strict.lt_iff_lt.mp
    ((l i).trans_lt ((v.mono d).trans_eq (l j).symm))
  have z : t 0 = 0 := skipSecond_strict.injective ((l 0).trans v.zero)
  have b : StrictMono r := fun i j d => skipSecond_strict.lt_iff_lt.mp
    ((u i).trans_lt ((v.inc (skipSecond_strict d)).trans_eq (u j).symm))
  have m (i) (d : i < t (n+1)) : r i = i := skipSecond_strict.injective
    ((u i).trans (v.fixed _ ((skipSecond_strict d).trans_eq (l _))))
  have o (i) : r (t i) = t (skipAt (n+1) i) := by
    apply skipSecond_strict.injective
    rw [u,l,v.along,l]
  have w : Preserves (n+1) t r := ⟨⟨a,z⟩,b,m,o⟩
  refine ⟨t,r, w,⟨⟨skipSecond_strict,rfl⟩,?_,w.action,fun i => (u i).symm⟩,
    fun i => (l i).symm,?_⟩
  · rw [l];exact v.action
  have d := w.positive
  rw [←l]
  cases j : t (n+1) <;> first | exact Nat.lt_succ_self _ | omega

end Preserves
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.tail_case
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.reduce
