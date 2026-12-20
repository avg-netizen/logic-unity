import LogicUnity.CrossRepo.JointPinsWellorderGrowingFrontiers

/-!
# Uniform lower bounds across later shifts

One feasible problem controls every column. The lower bounds are
strictly increasing along a cofinal subsequence and persist at every
later column. Their cofinal lists are bounded by the next critical
point, while each later bound needs a longer list.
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


open Cardinal Terms
variable {δ : ℕ → Ordinal.{u+1}}
local notation "act" => Bounds.actions A z
local notation "F" => fun n => Bounds.actions A (D n)

structure Growth (δ : ℕ → Ordinal.{u+1}) (g : ℕ → ℕ) : Prop where
  stages : StrictMono g
  increasing : StrictMono δ
  excluded : ∀ n, Frontier (D (g n)) (δ n)
  lengths : ∀ n, ∃ d : O, Reaches (δ n) d ∧ d < κ (g (n+1))

variable {g : ℕ → ℕ}

theorem Growth.eventually (h : Growth z δ g) (d : O) :
    ∃ n, ∀ k ≥ n, ¬ Reaches (δ k) d := by
  obtain ⟨n,l⟩ := orbit_cofinal z d
  refine ⟨n,fun k v w => ?_⟩
  have r : (A).crit (D (g k)) ≤ d := (h.excluded k).length _ w
  rw [crit_uWord] at r
  exact l.not_ge (((kappa_strictMono A z).monotone (v.trans h.stages.le_apply)).trans r)

theorem one_growth (h : ¬Critical) :
    ∃ R : Bounds.Problem, ∃ t : R.Feasible act,
    ∃ (δ : ℕ → Ordinal.{u+1}) (g : ℕ → ℕ), Growth z δ g ∧ ∀ n k, g n ≤ k → ∀ d,
      ∃ a b, Blocking (D k) R (column z t k) (column z t (k+1)) d a b ∧
        δ n ≤ R.rank ((F) k) b (column z t k a) := by
  obtain ⟨R,t,v⟩ := one_problem_high z h
  choose γ u m using v
  obtain ⟨g,s,e,r,w⟩ := growing z u
  refine ⟨R,t,γ ∘ g,g,⟨s,e,fun n => u _,w⟩,?_⟩
  intro n k l d
  obtain ⟨a,b,c,jr⟩ := m k d
  exact ⟨a,b,c,(r n k l).trans jr⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Growth.eventually
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.one_growth
