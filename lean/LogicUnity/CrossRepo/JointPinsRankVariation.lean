import LogicUnity.CrossRepo.JointPinsRankContinuity

/-!
# A second actual generator with prescribed finite behaviour

Precomposing with a high-critical word changes the action at that critical
point. Both generators come from one algebra, with all the normalized
observations in common.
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

theorem vary (d : O) : ∃ n : ℕ,
    let w := (C).comp z (uWord A z n)
    d < kappa A z n ∧ EqualBelow d z w ∧ (A).act z (kappa A z n) < (A).act w (kappa A z n) := by
  obtain ⟨n,q⟩ := orbit_cofinal z d
  refine ⟨n,q,?_,?_⟩
  · intro x m
    have p : d < (A).crit (uWord A z n) := (crit_uWord A z n).symm ▸ q
    have e := Strong.below_obj (a:=(uWord A z n).val) (uWord A z n).prop
      ((H).increasing p.le m)
    exact congrArg z.val.val e.symm
  rw [(C).act_comp, ←crit_uWord A z n]
  exact (A).act_strictMono _ ((A).crit_lt _)

theorem finite_variation (cs : List Code) (d : O) :
    ∃ w : Ar, Observations z w ∧ EqualBelow d z w ∧
      (∀ c ∈ cs, EqualBelow d (Ev z c) (Ev w c) ∧ (A).crit (Ev z c) = (A).crit (Ev w c)) ∧
      ∃ i : O, d < i ∧ (A).act z i < (A).act w i := by
  obtain ⟨b,p⟩ := finite_bound z cs d
  obtain ⟨n,q,e,l⟩ := vary z (max b d)
  exact ⟨_,observations z _,e.lower (le_max_right _ _),p _ (e.lower (le_max_left _ _)),
    _,lt_of_le_of_lt (le_max_right _ _) q,l⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.vary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.finite_variation
