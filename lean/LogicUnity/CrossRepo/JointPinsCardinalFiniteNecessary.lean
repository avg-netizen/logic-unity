import LogicUnity.CrossRepo.JointPinsCardinalFiniteSufficient

/-!
# Any two omissions force the adjacent square law at their upper end

The smaller omission cancels from the diamond. The order inequality
on the actual shifts follows by slicing off their common fixed prefix.
On any action, a square inequality implies all preceding ones.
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

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

variable {e : ℕ → IterUlt M} {S : Set ℕ}

theorem lower (x : I) (i : ℕ) : omitSlot M (i+1) x ≤ omitSlot M i x := by
  induction i generalizing x with
  | zero =>
    rw [PairSlots.old_zero,PairSlots.old_one]
    exact (Duo.laws M).low x
  | succ i ih =>
    by_contra! h
    obtain ⟨a,⟨u,v⟩,w⟩ := M.U.nonempty_of_mem (M.U.inter_mem
      (M.U.inter_mem (slice_lt h) (Families.Blocks.slice_omit x i))
      (Families.Blocks.slice_omit x (i+1)))
    exact (ih (slice x a)).not_gt ((Eq.symm v).trans_lt (lt_of_lt_of_eq u w))

def Kept (z : D.A) (e : ℕ → I) (i : ℕ) :=
  ∀ j, e (step z i j) = omitSlot M i (e j)

theorem Kept.cancel (a : Kept z e i) (b : Kept z e (j+1)) (h : i ≤ j) :
    Kept z e j := by
  intro m
  apply (PairSlots.omit_strict M i).injective
  rw [←a,←diamond z h,b,a,PairSlots.omits i j h]

def Square (z : D.A) (i : ℕ) := ∀ x, step z (i+1) x ≤ step z i x

theorem Square.prev (q : Square z (i+1)) : Square z i := by
  intro x
  have t := q (step z 0 x)
  rw [diamond z (Nat.zero_le (i+1)),diamond z (Nat.zero_le i)] at t
  exact (increasing z 0).le_iff_le.mp t

theorem Square.down (q : Square z j) (l : i ≤ j) : Square z i := by
  induction j, l using Nat.le_induction with
  | base => exact q
  | succ j _ ih => exact ih q.prev

theorem Square.decreasing (q : Square z j) : Decreasing z (j+1) :=
  fun _ h => q.down (Nat.le_of_lt_succ h)

theorem required (h : Tracks S D z e) (a : i ∈ S) (b : j+1 ∈ S) (l : i ≤ j) :
    Square z j := by
  have x : Kept z e i := h.keeps i a
  have y : Kept z e (j+1) := h.keeps _ b
  intro t
  apply h.mono.le_iff_le.mp
  rw [y,(x.cancel y l)]
  exact lower _ _

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Kept.cancel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Square.decreasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.required
