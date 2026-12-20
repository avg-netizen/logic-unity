import LogicUnity.CrossRepo.JointPinsRankInjections

/-!
# Coding a universal coloring inside the source rank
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

variable [Nonempty X] (h : Strong a.val)

theorem encode (u : ∃ c : (ℕ → X) → X, Universal X c) (b : Set.Iio o) :
    ∃ c, Palette (hierarchy o) D.dom (levels o h.omegaIndex) c (levels o b) ∧
      ∀ t, objMem t (levels o b) → ∃ x, read c t = D.src x := by
  classical
  obtain ⟨col,z⟩ := u
  let f := fun t => col (fun n => Function.invFun D.src (read t (h.slot n)))
  obtain ⟨c,e⟩ := D.bound_code b f
  refine ⟨c,?_,fun t m => ⟨_,e t m⟩⟩
  intro g k y v
  obtain ⟨q,w⟩ := D.extract k
  obtain ⟨i,rfl⟩ := (D.source _).mp v
  obtain ⟨x,a'⟩ := z q i
  obtain ⟨_,s⟩ := sequence_code h D.dom
  obtain ⟨t,_,r⟩ := s (D.src ∘ q ∘ x) (fun _ => D.src_mem _)
  refine ⟨t,?_,?_⟩
  · intro p l m
    obtain ⟨n,rfl⟩ := h.slot_of l m
    exact ⟨_,D.src_mem (x n),(r n).trans (w _)⟩
  intro v b' p
  have eq : (fun n => Function.invFun D.src (read v (h.slot n))) = q ∘ x := by
    funext n
    rw [←p (h.slot n) (in_hierarchy.mpr ⟨_,rfl⟩) (h.slot_lt n),r n]
    exact Function.leftInverse_invFun D.src.injective _
  rw [e v b']
  exact congrArg D.src ((congrArg col eq).trans a')

end Carrier

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.encode
