import LogicUnity.CrossRepo.JointPinsFullLimitProfile
import LogicUnity.CrossRepo.JointPinsFullLimitEnumeration

/-!
The comparison criteria through familiar algebraic direct limits

Use one arbitrary enumeration at a time. There is no assumption of
regularity on the enumeration. Its positions select the regular words.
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

def LiveWF (L : Leveled) (p : ℕ → ℕ) := ∀ k, WellFounded ((profiles L p).Steel k)
def LevelsWF (L : Leveled) (p : ℕ → ℕ) := WellFoundedLT (profiles L p).Levels

theorem table_chain :
    CountableTest (D:=system L) (gen L) ↔ Enumerated (LiveWF L) := by
  rw [all_orders]
  have h : (fun p => WellFoundedLT (RealizeOrderLimit.Limit (series (D:=system L) (gen L) p))) =
      LiveWF L := funext fun p => propext ((wf_iff _).trans (position_steel L p))
  rw [h]

theorem critical_chain :
    CountableTest (D:=initial L) (root L) ↔ Enumerated (LevelsWF L) := by
  rw [all_orders]
  have h : (fun p => WellFoundedLT (RealizeOrderLimit.Limit (series (D:=initial L) (root L) p))) =
      LevelsWF L := funext fun p => propext ((wf_iff _).trans (position_levels L p))
  rw [h]

theorem both (h : CountableTest (D:=system L) (gen L)) :
    CountableTest (D:=initial L) (root L) := by
  rw [table_chain] at h
  rw [critical_chain]
  intro X _ _ e
  exact (profiles L _).level_order (h X e)

theorem lower (h : Tables) : Critical := by
  obtain ⟨L,b⟩ := h
  exact ⟨L,both L b⟩

theorem full_exact {T : Set (IterUlt M)} {κ : Cardinal.{u}}
    (l : ℵ₀ ≤ κ) (size : #T ≤ κ) (m : κ ≤ #Ω) :
    NativeOn Set.univ T κ ↔ ∃ L : Leveled, Enumerated (LevelsWF L) :=
  (Limit.exact l size m).trans (exists_congr critical_chain)

theorem full_faithful {T : Set (IterUlt M)} {κ : Cardinal.{u}}
    (l : ℵ₀ ≤ κ) (size : #T ≤ κ) (m : κ ≤ #Ω)
    (h : Enumerated (LiveWF L)) :
    FaithfulOn Set.univ T κ :=
  Limit.faithful l size m ⟨L,(table_chain L).mpr h⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.table_chain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.critical_chain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.both
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.full_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.full_faithful
