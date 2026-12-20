import LogicUnity.CrossRepo.JointPinsRankEvents

/-!
# Realizing every finitely supported function

A total function on a finite power has a graph table. Its image still
has a value at every target tuple, so a single target coordinate
represents the function of samples.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "κ" => firstMove a

universe v w
variable {P : Type v} {Ω : Type w}

namespace Carrier
variable {D : Carrier a.val Ω P}

def Extends (d t : Space o) (l : I ⊕ Unit → Space o) :=
  ∀ u : I → Space o, (∀ i, objMem (u i) d) →
    ∃ y, objMem y d ∧ Lookup t l (Sum.elim u (fun _ => y))

theorem extends_form [Finite I] (d t : J) (l : I ⊕ Unit → J) :
    Form (o:=o) (J:=Unit) (fun v _ => Extends (v d) (v t) (v ∘ l)) := by
  unfold Extends
  apply Form.allTuple
  apply Form.imp
  · apply Form.finite
    exact fun _ => Form.member _ _
  apply Form.exObj
  apply Form.conj (Form.member _ _)
  let r : J → (J ⊕ I) ⊕ Unit := Sum.inl ∘ Sum.inl
  let s : I ⊕ Unit → (J ⊕ I) ⊕ Unit := Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
  refine (lookup_form (r t) (r ∘ l) s).congr ?_
  intro v _
  have e : v ∘ s = Sum.elim ((v ∘ Sum.inl) ∘ Sum.inr) (fun _ => v (Sum.inr ())) := by
    funext i
    cases i <;> rfl
  rw [e]
  rfl

theorem map_extends [Finite I] (h : Strong a.val) {d t : Space o} {l : I ⊕ Unit → Space o}
    (e : Extends d t l) : Extends (a.val d) (a.val t) (a.val ∘ l) :=
  (h.form (extends_form (J:=Fin 2 ⊕ (I ⊕ Unit)) (I:=I)
    (.inl 0) (.inl 1) Sum.inr) (Sum.elim ![d,t] l)).mp e

theorem represents (D : Carrier a.val Ω P) (h : Strong a.val) [Finite I]
    (g : (I → Ω) → Ω) (p : I → P) :
    ∃ q, D.Large {s | s q = g (s ∘ p)} := by
  let R := fun x : I ⊕ Unit → Ω => x (.inr ()) = g (x ∘ Sum.inl)
  obtain ⟨t,l,w⟩ := D.relation h R
  have e : Extends D.dom t l := by
    intro u m
    choose v b using fun i => (D.source _).mp (m i)
    let j : I ⊕ Unit → Ω := Sum.elim v (fun _ => g v)
    have z : D.src ∘ j = Sum.elim u (fun _ => D.src (g v)) := by
      funext i
      cases i with
      | inl i => exact b i
      | inr => rfl
    exact ⟨_,D.src_mem (g v), z ▸ (w j).mpr rfl⟩
  obtain ⟨z,b,r⟩ := map_extends h e (D.dst ∘ p) (fun _ => D.dst_mem _)
  obtain ⟨q,rfl⟩ := (D.target _).mp b
  let k : I ⊕ Unit → P := Sum.elim p (fun _ => q)
  have m : D.dst ∘ k = Sum.elim (D.dst ∘ p) (fun _ => D.dst q) := by
    funext i
    cases i <;> rfl
  refine ⟨q,testFrame t l k,(holds_testFrame ..).mpr ?_,fun s a' => ?_⟩
  · rw [m]
    exact r
  exact (w (s ∘ k)).mp a'

theorem of_support [Nonempty Ω] (D : Carrier a.val Ω P) (h : Strong a.val)
    {F : Finset P} {g : (P → Ω) → Ω} (k : ∀ s t, Agree F s t → g s = g t) :
    ∃ q, D.Large {s | s q = g s} := by
  let r := fun v : Fin F.card → Ω => Function.extend (atF F) v (fun _ => Classical.arbitrary Ω)
  obtain ⟨q,w⟩ := D.represents h (g ∘ r) (atF F)
  refine ⟨q,w.mono fun s u => (show s q = g (r (s ∘ atF F)) from u).trans (k _ _ ?_)⟩
  apply agree_of_atF
  exact funext fun i => (atF_inj F).extend_apply (s ∘ atF F) (fun _ => Classical.arbitrary Ω) i

end Carrier


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.extends_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.map_extends
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.represents
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.of_support
