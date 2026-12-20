import LogicUnity.CrossRepo.JointPinsRankPalette
import LogicUnity.CrossRepo.JointPinsRankLabels

/-!
# Representing and reading injections on a bounded domain
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon SubtleOmega
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}

namespace Carrier
open Coloring
universe v w
variable {X : Type v} {P : Type w} (D : Carrier a.val X P)

theorem extract {g : Space o} (m : CopyOn D.dom g) :
    ∃ f : X ↪ X, ∀ i, D.src (f i) = read g (D.src i) := by
  have r (i) : ∃ p, D.src p = read g (D.src i) := by
    obtain ⟨y,q,e⟩ := m.1 _ (D.src_mem i)
    exact (D.source _).mp (e.symm ▸ q)
  choose f u using r
  refine ⟨⟨f,fun i k z => D.src.injective (m.2 _ _ (D.src_mem _) (D.src_mem _) ?_)⟩,u⟩
  rw [←u,←u,z]

theorem bound_code (b : Set.Iio o) (f : Space o → X) :
    ∃ g, ∀ r, objMem r (levels o b) → read g r = D.src (f r) := by
  let e : Set.Iio o := ⟨D.dom.val.rank,mem_vonNeumann.mp D.dom.prop⟩
  exact graph_code ho b e (D.src ∘ f)
    (fun r _ => rank_lt.mpr (rank_lt_of_mem (D.src_mem (f r))))

theorem store [Nonempty X] (b : Set.Iio o) (f : X ↪ X) (k : ∀ x, objMem (D.src x) (levels o b)) :
    ∃ g, CopyOn D.dom g ∧ ∀ i, read g (D.src i) = D.src (f i) := by
  let h := f ∘ Function.invFun D.src
  obtain ⟨g,r⟩ := D.bound_code b h
  have e (i) : read g (D.src i) = D.src (f i) := by
    rw [r _ (k i)]
    exact congrArg (D.src ∘ f) (Function.leftInverse_invFun D.src.injective i)
  refine ⟨g,⟨?_,?_⟩,e⟩
  · intro y v
    obtain ⟨i,rfl⟩ := (D.source _).mp v
    exact ⟨_,D.src_mem (f i),e i⟩
  intro y z v w t
  obtain ⟨i,rfl⟩ := (D.source _).mp v
  obtain ⟨j,rfl⟩ := (D.source _).mp w
  rw [e,e] at t
  exact congrArg D.src (f.injective (D.src.injective t))

end Carrier

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.extract
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.bound_code
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.store
