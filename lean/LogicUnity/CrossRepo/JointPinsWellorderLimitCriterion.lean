import LogicUnity.CrossRepo.JointPinsWellorderLimitObstruction
import LogicUnity.CrossRepo.JointPinsWellorderTailSolvable

/-!
# Exact limit obstruction to eventual reflection

Every column after a successful one is successful. Thus the
persistent high-edge alternative characterizes the absence of a
successful stage on this witness.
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
open Bounds

def Persistent :=
  ∃ R : Bounds.Problem, ∃ t : R.Feasible act, ∃ μ, LimitBound o μ ∧
    ∀ β < μ, ∃ n, ∀ k ≥ n, ∀ d, ∃ a b, R.lt a b ∧ d < column z t (k+1) a ∧
      column z t (k+1) b ≤ (U) k (column z t k a) ∧ β < R.rank ((F) k) b (column z t k a)

theorem persistent_iff : Persistent z ↔ ¬ ChosenStage z := by
  constructor
  · rintro ⟨R,t,μ,u,w⟩ c
    obtain ⟨n,m⟩ := w 0 (zero_le.trans_lt u.high)
    obtain ⟨r,l⟩ := c.exact z
    let k := max n r
    obtain ⟨a,b,e,_,p,_⟩ := m k (le_max_left ..) (κ 0)
    rw [l k (le_max_right ..) R t] at p
    exact (((A).act_strictMono (D k))
      ((Bounds.Problem.solves_least ((stage_iff z R k).mpr t)).1 _ _ e)).not_ge p
  intro c
  obtain ⟨R,t,u⟩ := (blocks_iff z).mp c
  have f (n) : ∃ δ, Frontier (D n) δ := by
    obtain ⟨_,_,w⟩ := u n (κ 0)
    obtain ⟨δ,_,r⟩ := w.failure.frontier (D n)
    exact ⟨δ,r⟩
  choose γ r using f
  obtain ⟨g,s,e,v,l⟩ := growing z r
  have p : Growth z (γ ∘ g) g := ⟨s,e,fun _ => r _,l⟩
  refine ⟨R,t,_,p.bound z,?_⟩
  intro β h
  obtain ⟨i,m⟩ := Ordinal.lt_iSup_iff.mp h
  refine ⟨g i,?_⟩
  intro k b d
  obtain ⟨a,c,w⟩ := u k d
  exact ⟨a,c,w.edge,w.high,w.cut,m.trans_le ((v i k b).trans ((r k).bound _ w.failure))⟩

theorem no_persistent_iff : ¬ Persistent z ↔ ∃ n, Solvable ((F) n) := by
  rw [persistent_iff,not_not,chosenStage_iff]

theorem no_persistent (h : ¬ Persistent z) : Critical ∧ Tables := by
  obtain ⟨_,v⟩ := (no_persistent_iff z).mp h
  exact ⟨v.critical,v.tables⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.persistent_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.no_persistent_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.no_persistent
