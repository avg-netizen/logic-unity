import LogicUnity.CrossRepo.JointPinsCardinalFirstThreshold

/-!
# Moving the first omission result past fixed coordinates

When the prescribed orbit is consecutive up to a given slot,
slicing off its fixed prefix reduces that slot to the first one.
No restriction is imposed on subsequent gaps.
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

namespace Later
open First
variable {H F G K : Set (IterUlt M)} {x y : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M


def tail (p : ℕ → ℕ) (i : ℕ) := p (i+1)-1

theorem tail_mono (a : StrictMono p) : StrictMono (tail p) := by
  intro i j h
  have m : p (i+1) < p (j+1) := a (Nat.succ_lt_succ h)
  have b : 1 ≤ p (i+1) := (Nat.succ_pos _).trans_le (a.id_le (i+1))
  exact Nat.sub_lt_sub_right b m

theorem split (a : StrictMono p) (l : p 0 = 0) (x : I) :
    {d | slice (shift M _ a x) d = shift M _ (tail_mono a) (slice x d)} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (val_shift a x)) fun d u => ?_
  apply (eq_iff_ae _ _).mpr
  have b := ae_comp (tail_mono a) (val_slice x d)
  refine (((u.inter (val_slice (shift M _ a x) d)).inter b).inter
    (val_shift (tail_mono a) (slice x d))).mono ?_
  rintro w ⟨⟨⟨e,g⟩,t⟩,f⟩
  have j : push d w ∘ p = push d (w ∘ tail p) := by
    funext i
    cases i with
    | zero => rw [Function.comp_apply,l]; rfl
    | succ i =>
      have k : p (i+1) = tail p i + 1 := (Nat.sub_add_cancel
        ((Nat.succ_pos _).trans_le (a.id_le (i+1)))).symm
      rw [Function.comp_apply,k]; rfl
  exact (Eq.trans g e).trans ((congrArg (val x) j).trans (Eq.trans f t).symm)

structure At (n : ℕ) (p q : ℕ → ℕ) : Prop where
  left : StrictMono p
  right : StrictMono q
  consecutive : ∀ i ≤ n, p i = i
  fixed : ∀ i < n, q i = i
  next : ∀ i, q (p i) = p (skipAt n i)

theorem At.blocks (v : At n p q) : Blocks p := ⟨v.left,v.consecutive 0 (Nat.zero_le _)⟩

theorem At.one (v : At 0 p q) : Axis p q :=
  ⟨v.blocks,v.right,fun i => by rw [v.next];simp [skipAt]⟩

theorem At.tail (v : At (n+1) p q) : At n (tail p) (tail q) := by
  refine ⟨tail_mono v.left,tail_mono v.right,?_,?_,?_⟩
  · intro i h
    rw [Later.tail,v.consecutive _ (Nat.succ_le_succ h)]
    omega
  · intro i h
    rw [Later.tail,v.fixed _ (Nat.succ_lt_succ h)]
    omega
  intro i
  have d : Later.tail p i + 1 = p (i+1) := Nat.sub_add_cancel
    ((Nat.succ_pos _).trans_le (v.left.id_le (i+1)))
  have k : skipAt (n+1) (i+1) = skipAt n i + 1 := by by_cases c : i < n <;> simp [skipAt,c]
  rw [Later.tail,d,v.next,k,Later.tail]

end Later
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.tail_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.At.blocks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.At.one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.At.tail
