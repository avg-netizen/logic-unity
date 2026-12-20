import LogicUnity.CrossRepo.JointPinsWellorderVariableTrace
import LogicUnity.CrossRepo.JointPinsWellorderSafeType
import LogicUnity.CrossRepo.JointPinsWellorderOne

/-!
# One-input test for predilators of arbitrary trace size

The common countable profile embeds into the first uncountable
ordinal. Trace labels may continue varying with the two samples.
Thus a single output controls preservation of the whole sampled
well-founded part.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open RnDilatorIteratedCollapse (Predilator Dilator Trace normalForm_exists_unique compEmb)
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {σ τ : Type} [LinearOrder σ] [LinearOrder τ]
variable {p q : Set.Iio o}

theorem first_preserved : Preserves z FirstUncountable := by
  have u : Uncountable O := by
    constructor
    intro h
    haveI := wide z 0
    exact not_countable (inferInstance : Countable (Set.Ico (κ 0) (κ (0+1))))
  apply (safe_lift z _).mp
  refine (Terms.Safe.base z).mono z ?_
  have f : typeLT FirstUncountable = Ordinal.omega 1 := Ordinal.type_toType _
  rw [f,Ordinal.lift_omega,Ordinal.lift_one]
  apply le_of_not_gt
  intro l
  rw [Cardinal.lt_omega_iff_card_lt,Ordinal.card_type] at l
  exact (Cardinal.aleph_one_le_iff.mpr (Cardinal.aleph0_lt_mk_iff.mpr u)).not_gt l

theorem SampledDilator.of_one (P : Predilator) (X : Type)
    [LinearOrder X] [WellFoundedLT X] [Uncountable X] (h : Preserves z (P.obj X)) :
    SampledDilator z P := by
  intro W _ m f x t
  obtain ⟨Z,jZ,wZ,cZ,g,r⟩ := m.project z P t
  obtain ⟨e⟩ := countable_inside Z X
  exact h.pull z (P.map e) g x r

theorem one_sample (P : Predilator) :
    SampledDilator z P ↔ Preserves z (P.obj FirstUncountable) := by
  letI := first_uncountable
  exact ⟨fun h => h _ (first_preserved z),SampledDilator.of_one z P _⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.first_preserved
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.SampledDilator.of_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.one_sample
