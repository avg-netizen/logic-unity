import LogicUnity.CrossRepo.JointPinsRankRestrictions

/-!
# Uniform bounds for a finite family of programs

Restrictions of the generator suffice for literal agreement of all outputs
through the requested rank, including their actual critical points.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists
open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RealizeQiTrace
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
variable {P Q : Pat} {T : Deck} {ms : List ℕ}

open SubtleOmega (Fact)
local notation "γ" => RealizeAbstractTables.gamma A
local notation "Ev" => RealizeQiSource.eval C
local notation "ShapeI" => ReflectionCompletion.ShapedFacts.Shape

local notation "O" => Set.Iio o
local notation "H" => horizon ho
local notation "Ar" => Self ho
variable {d b : Set.Iio o} {u v t w : (universeAlgebra ho).A}

theorem program_bound (c : Code) (d : O) :
    ∃ b : O, ∀ w : Ar, EqualBelow b z w → EqualBelow d (Ev z c) (Ev w c) := by
  induction c generalizing d with
  | gen => exact ⟨d, fun _ e => e⟩
  | app s t hs ht =>
    obtain ⟨e,h⟩ := application_bound d (Ev z t)
    obtain ⟨i,p⟩ := hs e
    obtain ⟨k,q⟩ := ht d
    exact ⟨max i k, fun w f => h (q w (f.lower (le_max_right _ _)))
      (p w (f.lower (le_max_left _ _)))⟩
  | comp s t hs ht =>
    obtain ⟨i,p⟩ := hs ((A).act (Ev z t) d)
    obtain ⟨k,q⟩ := ht d
    exact ⟨max i k, fun w f => (q w (f.lower (le_max_right _ _))).comp
      (p w (f.lower (le_max_left _ _)))⟩

theorem finite_bound (cs : List Code) (d : O) :
    ∃ b : O, ∀ w : Ar, EqualBelow b z w → ∀ c ∈ cs,
      EqualBelow d (Ev z c) (Ev w c) ∧ (A).crit (Ev z c) = (A).crit (Ev w c) := by
  induction cs with
  | nil => exact ⟨d, by simp⟩
  | cons c cs ih =>
    let i := (A).crit (Ev z c)
    let e : O := ⟨succ i.val, ho.succ_lt i.prop⟩
    obtain ⟨j,p⟩ := program_bound z c (max d e)
    obtain ⟨k,q⟩ := ih
    refine ⟨max j k,?_⟩
    intro w h a m
    rcases List.mem_cons.mp m with rfl|m
    · have l := p w (h.lower (le_max_left _ _))
      exact ⟨l.lower (le_max_left _ _),l.crit (lt_of_lt_of_le
        (show i < e from lt_succ i.val) (le_max_right _ _))⟩
    exact q w (h.lower (le_max_right _ _)) a m

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.finite_bound
