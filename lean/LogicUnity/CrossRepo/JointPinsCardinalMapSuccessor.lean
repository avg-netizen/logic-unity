import LogicUnity.CrossRepo.JointPinsCardinalMapWalk

/-!
# Successor preservation for all shifts, including those moving the first seed
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource




namespace SingleMap
open First
variable {L : Leveled} {n i j : ℕ} {p q r f g : ℕ → ℕ}
variable {F H : Set (IterUlt M)} {x y z : IterUlt M}
local notation "σ" => seed (M:=M)

open AnySlot
local notation "O" => AnySlot.zero M

theorem next_up (t : Next x y) : Next (up M x) (up M y) := by
  refine ⟨up_strict t.1,fun z l => le_of_not_gt (fun m => ?_)⟩
  obtain ⟨a,b,d⟩ := M.U.nonempty_of_mem (M.U.inter_mem (lt_up.mp l) (up_lt.mp m))
  exact d.not_ge (t.2 _ b)

theorem next_aux (j : ℕ) (h : StrictMono f) (l : f 0 < j) (t : Next x y) :
    Next (shift M _ h x) (shift M _ h y) := by
  induction j generalizing f with
  | zero => omega
  | succ j r =>
    rcases (Nat.zero_le (f 0)).eq_or_lt with w|w
    · exact t.shift ⟨h,w.symm⟩
    let g := fun i => f i - 1
    have d (i) : 0 < f i := w.trans_le (h.monotone (Nat.zero_le _))
    have s : StrictMono g := fun i _ a => Nat.sub_lt_sub_right (d i) (h a)
    have a : f = (fun p => p+1) ∘ g := by
      funext i
      exact (Nat.sub_add_cancel (d i)).symm
    have e (z : I) : shift M _ h z = up M (shift M _ s z) := by
      rw [up,←shift_comp]
      exact (RealizePair.slot_agree _ _ _).mpr fun i _ => congrFun a i
    rw [e,e]
    exact next_up (r s (by unfold g;omega))

theorem next_shift (h : StrictMono f) (t : Next x y) :
    Next (shift M _ h x) (shift M _ h y) :=
  next_aux _ h (Nat.lt_succ_self _) t

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.next_up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.next_aux
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.next_shift
