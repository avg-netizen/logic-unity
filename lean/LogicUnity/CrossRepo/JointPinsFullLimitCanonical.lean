import LogicUnity.CrossRepo.JointPinsFullLimitProfile

/-!
The self-application chain is precisely comparison on ω

Two kinds of names give the cap test and the full Laver–Steel test
respectively.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

open RealizeOrderLimit (advance advance_before advance_step leg Down wf_iff compare_lt)
variable {c : ℕ → Finset X} {d : ℕ → ℕ ↪o ℕ}
open RealizeQiUniversality (initial root)
open RealizeDirect (Series)
open RealizeDyadicSlots (move start move_congr)
open RealizeDyadicApplication (query query_move)
open RealizeLaverLimit (regular_word image_word render_word)
open AppDyadicOutputBound AppMovingSameCapNumeric AppMovingSameCapSubsumes
open RealizeBlockLimit (caps bonds caps_down block_iff)
variable (L : Leveled) (p₀ : ℕ → ℕ)

theorem self_profile : profiles L (· + 2) = RealizeDirect.canonical L := by
  have e : (fun i => RealizeLaverLimit.word (uL (i+2))) =
      (fun i => RealizeLaverLimit.word (tr L i)) := by
    funext i
    apply RealizeLaverLimit.ext
    intro k
    change evalL k (uL (i+2)) = evalL k (tr L i)
    unfold tr AppMovingObserverBarrier.transition
    rw [uWord_canonical,read_mk]
  unfold profiles RealizeDirect.canonical
  congr 1

theorem first_levels :
    WellFounded (Less (X:=ℕ) (D:=initial L) (root L)) ↔
      WellFounded (AppMovingCapWF.DLim (canonicalAlgebra L) AppDyadicOutputBound.generator) := by
  rw [first _ 2,←levels,self_profile,RealizeDirect.canonical_steps,caps_down]

theorem first_bands :
    WellFounded (Less (X:=ℕ) (D:=initial L) (root L)) ↔
      ∀ b, AppMovingCapWF.BandWF (canonicalAlgebra L) AppDyadicOutputBound.generator b :=
  (first_levels L).trans (AppMovingCapWF.dlim_wf_iff_bands _ _)

theorem first_slots :
    WellFounded (Less (X:=ℕ) (D:=system L) (gen L)) ↔ SameCapBlock L := by
  rw [first _ 2,←slots_eq,self_profile,RealizeDirect.canonical_slots,block_iff]

theorem first_steel :
    WellFounded (Less (X:=ℕ) (D:=system L) (gen L)) ↔
      ∀ k, WellFounded ((RealizeDirect.canonical L).Steel k) :=
  (first_slots L).trans (RealizeDirect.exact_block L)

theorem requires_bands (h : CountableTest (D:=initial L) (root L)) :
    ∀ b, AppMovingCapWF.BandWF (canonicalAlgebra L) AppDyadicOutputBound.generator b :=
  (first_bands L).mp (h ℕ)

theorem requires_block (h : CountableTest (D:=system L) (gen L)) : SameCapBlock L :=
  (first_slots L).mp (h ℕ)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.self_profile
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.first_levels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.first_bands
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.first_slots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.first_steel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.requires_bands
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.requires_block
