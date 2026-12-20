import LogicUnity.CrossRepo.JointPinsFullLimitRender
import LogicUnity.CrossRepo.JointPinsFullLimitSteel
import LogicUnity.CrossRepo.JointPinsFullLimitCanonical

/-!
Exact strength of a dilator realization

A dilator carrying the omissions at ω exists exactly when the
intrinsic predilator is a dilator. Neither direction uses a measure.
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
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}
variable {E : Predilator} {g : ℕ → E.obj ℕ}

def Realizable (z : D.A) : Prop :=
  ∃ (P : Dilator) (g : ℕ → P.obj ℕ), Faces z P.toPredilator g

def Preserves (z : D.A) : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFoundedLT (Obj z X)

theorem any_dilator (h : Realizable z) : CountableTest z := by
  obtain ⟨P,g,u⟩ := h
  exact (countable_iff z).mpr (u.forced fun _ _ _ => ⟨P.preserves_wf wellFounded_lt⟩)

theorem realizes_iff (z : D.A) : Realizable z ↔ CountableTest z :=
  ⟨any_dilator,fun h => ⟨dilator h,anchor z,own z⟩⟩

theorem preserves_iff (z : D.A) : Preserves z ↔ Realizable z :=
  (show Preserves z ↔ CountableTest z from
    ⟨fun h => (countable_iff z).mpr ((own z).forced h),fun h _ _ _ => preserves h⟩).trans
      (realizes_iff z).symm

open RealizeQiUniversality (initial root)

theorem levels_iff (L : Leveled) :
    Realizable (D:=initial L) (root L) ↔ Enumerated (LevelsWF L) :=
  (realizes_iff _).trans (critical_chain L)

theorem steel_iff (L : Leveled) :
    Realizable (D:=system L) (gen L) ↔ Enumerated (LiveWF L) :=
  (realizes_iff _).trans (table_chain L)

theorem critical_iff :
    Critical ↔ ∃ L : Leveled, Realizable (D:=initial L) (root L) :=
  exists_congr fun _ => (realizes_iff _).symm

theorem tables_iff :
    Tables ↔ ∃ L : Leveled, Realizable (D:=system L) (gen L) :=
  exists_congr fun _ => (realizes_iff _).symm

theorem native_iff {T : Set (IterUlt M)} {κ : Cardinal.{u}}
    (l : ℵ₀ ≤ κ) (size : #T ≤ κ) (m : κ ≤ #Ω) :
    NativeOn Set.univ T κ ↔ ∃ L : Leveled, Realizable (D:=initial L) (root L) :=
  (Limit.exact l size m).trans critical_iff

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.any_dilator
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.realizes_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.preserves_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.levels_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.steel_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.critical_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.tables_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.native_iff
