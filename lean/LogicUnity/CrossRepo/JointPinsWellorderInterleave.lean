import LogicUnity.CrossRepo.JointPinsWellorderColumns

/-!
# Order-only comparison arbitrarily far along the sequence

Per problem choose one finite shift and a cutoff. Only test strict
edges above that cutoff. The image of the lower endpoint of such an
edge must still be below the next column's upper endpoint. This
weak-looking condition is equivalent to exact preservation of
every minimum at one uniform stage.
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


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins
local notation "first" => Bounds.Problem.least
variable (t : R.Feasible (Bounds.actions (universeAlgebra ho) z))

theorem column_bounds (n i : ℕ) :
    column z t n i ≤ column z t (n+1) i ∧
      column z t (n+1) i ≤ (U) n (column z t n i) := by
  rw [column_next]
  exact transferred (D n) _ _ i

def Interleave :=
  ∀ (R : Bounds.Problem) (t : R.Feasible act), ∃ n d, ∀ a b, R.lt a b →
    d < column z t (n+1) a → (U) n (column z t n a) < column z t (n+1) b

theorem blocks_iff : ¬ ChosenStage z ↔
    ∃ R : Bounds.Problem, ∃ t : R.Feasible act, ∀ n d, ∃ a b,
      Blocking (D n) R (column z t n) (column z t (n+1)) d a b := by
  constructor
  · intro h
    unfold ChosenStage at h
    push Not at h
    obtain ⟨R,t,v⟩ := h
    refine ⟨R,t,?_⟩
    intro n d
    rw [column_next]
    exact not_clear (D n) _ _ (v n) d
  rintro ⟨R,t,w⟩ h
  obtain ⟨n,k⟩ := h R t
  obtain ⟨d,m⟩ := k ((higher_iff z R n).mpr t)
  obtain ⟨a,b,u⟩ := w n d
  rw [column_next] at u
  obtain ⟨y,v,c,l⟩ := m _ _ u.edge
  exact u.missed y c l v

theorem interleave_iff : Interleave z ↔ ∃ n, Solvable (Bounds.actions A (D n)) := by
  constructor
  · intro h
    apply (chosenStage_iff z).mp
    by_contra t
    obtain ⟨R,m,k⟩ := (blocks_iff z).mp t
    obtain ⟨n,d,l⟩ := h R m
    obtain ⟨a,b,u⟩ := k n d
    exact (l a b u.edge u.high).not_ge u.cut
  rintro ⟨n,p⟩ R t
  refine ⟨n,κ 0,?_⟩
  intro a b l _
  rw [column_next]
  obtain ⟨h,w⟩ := (exactMinima_iff A (D n)).mpr p R ((higher_iff z R n).mpr t)
  rw [w]
  exact ((A).act_strictMono (D n)) ((Bounds.Problem.solves_least h).1 a b l)

theorem Interleave.critical (h : Interleave z) : Critical :=
  (ChosenStage.critical z) ((chosenStage_iff z).mpr ((interleave_iff z).mp h))

theorem Interleave.tables (h : Interleave z) : Tables := critical_tables.mp (h.critical z)

theorem one_problem (h : ¬Critical) :
    ∃ R : Bounds.Problem, ∃ t : R.Feasible act, ∀ n d, ∃ a b,
      Blocking (D n) R (column z t n) (column z t (n+1)) d a b :=
  (blocks_iff z).mp fun u => h (u.critical z)


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.column_bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.blocks_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.interleave_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Interleave.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Interleave.tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.one_problem
