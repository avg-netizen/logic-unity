import LogicUnity.CrossRepo.JointPinsCardinalGapRise

/-!
# Transport of one increasing sequence to every later gap

All earlier slots remain fixed. Consequently these copies commute
with every reindexing that fixes the prefix below the original gap.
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
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

namespace Wide
open Direct Full.Thin
open JointPinsRoom.Blocks (floor col)
variable {n i j : ℕ} {ι : Type u} {c : Cardinal.{u}} {A : Set (Set Ω)}

variable {y : ℕ → IterUlt M}

structure Row (M : NormalMeasure Ω) (n : ℕ) (A : Set (Set Ω)) (y : ℕ → IterUlt M) : Prop where
  zero : y 0 = seed (M:=M) n
  mono : StrictMono y
  top : ∀ j, y j < seed (M:=M) (n+1)
  meets : ∀ j, ∀ T ∈ A, MemLift M T (y j)

def move (n j a : ℕ) : ℕ := if a < n then a else a + (j-n)

theorem moving (n j : ℕ) : StrictMono (move n j) := by
  intro a b u
  unfold move
  split_ifs <;> omega

def point (n : ℕ) (y : ℕ → I) (j k : ℕ) : I :=
  if k = 0 then s j else shift M _ (moving n j) (y k)

theorem base (n : ℕ) (y : ℕ → I) (j : ℕ) : point n y j 0 = s j := if_pos rfl

variable (v : Row M n A y)
include v

theorem moved (h : n ≤ j) (k : ℕ) :
    point n y j k = shift M _ (moving n j) (y k) := by
  by_cases e : k = 0
  · rw [e,base,v.zero,shift_seed,show move n j n = j by simp [move];omega]
  exact if_neg e

theorem point_mono (h : n ≤ j) : StrictMono (point n y j) := by
  intro a b u
  rw [moved v h,moved v h]
  exact shift_strictMono _ _ _ (v.mono u)

theorem natural (d : StrictMono q) (f : ∀ a < n, q a = a) (j k : ℕ)
    (u : k = 0 ∨ n ≤ j) :
    shift M _ d (point n y j k) = point n y (q j) k := by
  by_cases w : k = 0
  · rw [w,base,base,shift_seed]
  rw [point,point,if_neg w,if_neg w,←shift_comp]
  apply (RealizePair.slot_agree _ _ _).mpr
  intro a t
  have h := (RealizePair.slots_below _ _).mp (v.top k) a t
  simp only [Function.comp_apply,move]
  by_cases l : a < n
  · simp [l,f a l]
  have e : a = n := by omega
  subst a
  have b := u.resolve_left w
  have eq : n + (j - n) = j := by omega
  have m : j ≤ q j := d.id_le j
  simp only [if_neg (lt_irrefl n),eq]
  omega

theorem hit (u : ∀ T ∈ A, T ∈ M.U) (j k : ℕ) (T : Set Ω) (e : T ∈ A) :
    MemLift M T (point n y j k) := by
  unfold point
  split
  · exact (memLift_seed _ _ _).mpr (u T e)
  exact (shift_memLift_iff _ _ _ _ _).mpr (v.meets k T e)

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.moving
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.moved
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.point_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.hit
