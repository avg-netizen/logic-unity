import LogicUnity.CrossRepo.JointPinsWellorderBinaryOrbit

/-!
# Two actual orbital labels at every vertex

The left label depends only on depth and the initial bound. The
right label is at most the depth and the single bit can switch it
to a strict edge. No weak identity edge is part of the test.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


namespace Binary

variable {c : Word → Bool} {p : Word → α} {R : Problem} {r : ℕ}
variable [WellFoundedLT α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A)
local notation "U" => actions B J
local notation "κ" => kappa B J

def Dynamic :=
  ∀ N (c : Word → Bool) (p : Word → α) (a : α), a < κ N →
    OrbitTree (tail U) N c p → p [] ≤ (U) 0 a →
      ∃ q, OrbitTree U N c q ∧ q [] ≤ a

theorem of_test (h : Test U) : Dynamic B J := by
  intro N c p a e t l
  have u : p [] < κ (N+1) := l.trans_lt (B.act_strictMono J e)
  obtain ⟨q,m,w⟩ := h c p a (tail_fixed B J u t) l
  exact ⟨q,m.orbit (fun k _ => (B.act_strictMono _).le_apply) N,w⟩

theorem of_dynamic (cof : ∀ a, ∃ n, a < κ n) (h : Dynamic B J) : Test U := by
  intro c p a m l
  obtain ⟨N,v⟩ := cof a
  obtain ⟨q,t,w⟩ := h N c p a v
    (m.orbit (fun k _ => (B.act_strictMono _).le_apply) N) l
  exact ⟨q,orbit_fixed B J (w.trans_lt v) t,w⟩

theorem dynamic_iff (cof : ∀ a, ∃ n, a < κ n) : Dynamic B J ↔ Solvable U :=
  (show Dynamic B J ↔ Test U from ⟨of_dynamic B J cof,of_test B J⟩).trans
    (iff_solvable (fun _ => B.act_strictMono _))

theorem Dynamic.critical (cof : ∀ a, ∃ n, a < κ n) (h : Dynamic B J) : Critical :=
  ((dynamic_iff B J cof).mp h).critical

theorem Dynamic.tables (cof : ∀ a, ∃ n, a < κ n) (h : Dynamic B J) : Tables :=
  ((dynamic_iff B J cof).mp h).tables

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.of_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.of_dynamic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.dynamic_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.Dynamic.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.Dynamic.tables
