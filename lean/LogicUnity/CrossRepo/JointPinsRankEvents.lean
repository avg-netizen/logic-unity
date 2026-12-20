import LogicUnity.CrossRepo.JointPinsRankLookup

/-!
# Decision of every event with finite support

Every finite test or its negation holds at the given tuple of target
points. The coding theorem puts arbitrary events with finite support
in this form.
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

def testFrame [Finite I] (t : Space o) (l : I → Space o) (p : I → P) : Frame o P where
  I := Unit ⊕ I ⊕ I
  fin := inferInstance
  arg := Sum.elim (fun _ => .inl t) (Sum.elim (Sum.inl ∘ l) (Sum.inr ∘ p))
  test v _ := Lookup (v (.inl ())) (fun i => v (.inr (.inl i))) (fun i => v (.inr (.inr i)))
  legal := lookup_form (I:=I) (J:=Unit ⊕ I ⊕ I) (Sum.inl ()) (fun i => .inr (.inl i)) (fun i => .inr (.inr i))

theorem holds_testFrame [Finite I] (t : Space o) (l : I → Space o) (p : I → P)
    (f : Space o → Space o) (x : P → Space o) :
    (testFrame t l p).Holds f x ↔ Lookup (f t) (f ∘ l) (x ∘ p) := Iff.rfl

def Agree (F : Finset P) (s t : P → Ω) : Prop := ∀ p ∈ F, s p = t p

noncomputable def atF (F : Finset P) : Fin F.card → P := Subtype.val ∘ F.equivFin.symm

theorem atF_inj (F : Finset P) : Function.Injective (atF F) :=
  Subtype.val_injective.comp F.equivFin.symm.injective

theorem atF_mem (F : Finset P) (p : P) (t : p ∈ F) : ∃ i, atF F i = p :=
  ⟨F.equivFin ⟨p,t⟩,by simp [atF]⟩

theorem agree_of_atF {F : Finset P} {s t : P → Ω} (e : s ∘ atF F = t ∘ atF F) :
    Agree F s t := by
  intro p m
  obtain ⟨i,rfl⟩ := atF_mem F p m
  exact congrFun e i

theorem decided (D : Carrier a.val Ω P) (h : Strong a.val)
    {F : Finset P} {T : Set (P → Ω)} (k : ∀ s t, Agree F s t → s ∈ T → t ∈ T) :
    D.Large T ∨ D.Large Tᶜ := by
  classical
  let R := fun x : Fin F.card → Ω => ∃ s ∈ T, s ∘ atF F = x
  obtain ⟨t,l,w⟩ := D.relation h R
  let c := testFrame t l (atF F)
  have r (s : P → Ω) : c.Holds id (D.src ∘ s) ↔ s ∈ T := by
    refine (w (s ∘ atF F)).trans ⟨?_,fun u => ⟨s,u,rfl⟩⟩
    rintro ⟨u,m,e⟩
    exact k u s (agree_of_atF e) m
  by_cases u : c.Holds a.val D.dst
  · exact .inl ⟨c,u,fun s => (r s).mp⟩
  exact .inr ⟨c.invert,u,fun s => (not_congr (r s)).mp⟩

end Carrier


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.holds_testFrame
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.atF_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.decided
