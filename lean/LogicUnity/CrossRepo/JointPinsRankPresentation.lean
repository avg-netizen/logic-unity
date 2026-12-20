import LogicUnity.CrossRepo.JointPinsRankFunctions

/-!
# A presentation of the full image order

The support of a target point is its singleton. Samples are unrestricted
assignments of source points to target points. Finite tests decide the
order and equality, and countable fusion applies even for varying
supports.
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

variable [Nonempty Ω] [Nonempty P]

theorem finite_nonempty (h : Strong a.val) {T : Set (P → Ω)} (m : D.Large T) :
    T.Nonempty := by
  obtain ⟨s,w⟩ := fusion h (fun _ => T) (fun _ => m)
  exact ⟨_,w 0⟩

theorem criterion (D : Carrier a.val Ω P) (h : Strong a.val) (c : Frame o P) :
    c.Holds a.val D.dst ↔ D.Large {s | c.Holds id (D.src ∘ s)} := by
  refine ⟨fun t => ⟨c,t,fun _ => id⟩,fun m => ?_⟩
  by_contra u
  have k : D.Large {s | ¬c.Holds id (D.src ∘ s)} := ⟨c.invert,u,fun _ => id⟩
  obtain ⟨_,t,v⟩ := finite_nonempty h (m.inter k)
  exact v t

theorem eq_large (D : Carrier a.val Ω P) (h : Strong a.val) (p q : P) :
    p = q ↔ D.Large {s | s p = s q} := by
  let c : Frame o P :=
    ⟨Fin 2,inferInstance,![.inr p,.inr q],fun v _ => v 0 = v 1,Form.eq _ _⟩
  have e : D.dst p = D.dst q ↔ D.Large {s | D.src (s p) = D.src (s q)} :=
    D.criterion h c
  simp only [Function.Embedding.apply_eq_iff_eq] at e
  exact e

theorem const_large (D : Carrier a.val Ω P) (h : Strong a.val) (p : P) (i : Ω) :
    D.dst p = a.val (D.src i) ↔ D.Large {s | s p = i} := by
  let c : Frame o P :=
    ⟨Fin 2,inferInstance,![.inr p,.inl (D.src i)],fun v _ => v 0 = v 1,Form.eq _ _⟩
  have e : D.dst p = a.val (D.src i) ↔ D.Large {s | D.src (s p) = D.src i} :=
    D.criterion h c
  simpa only [Function.Embedding.apply_eq_iff_eq] using e

theorem has_coordinate (D : Carrier a.val Ω P) (h : Strong a.val)
    (F : Finset P) (g : (P → Ω) → Ω) :
    ∃ q, (∀ s t, Agree F s t → g s = g t) → D.Large {s | s q = g s} := by
  by_cases t : ∀ s u, Agree F s u → g s = g u
  · obtain ⟨q,w⟩ := D.of_support h t
    exact ⟨q,fun _ => w⟩
  exact ⟨Classical.arbitrary P,fun w => (t w).elim⟩

variable [LinearOrder Ω] [LinearOrder P]

structure OrderedByMem (D : Carrier a.val Ω P) : Prop where
  source : ∀ i j, objMem (D.src i) (D.src j) ↔ i < j
  target : ∀ p q, objMem (D.dst p) (D.dst q) ↔ p < q

theorem OrderedByMem.lt_large (b : D.OrderedByMem) (h : Strong a.val) (p q : P) :
    p < q ↔ D.Large {s | s p < s q} := by
  let c : Frame o P :=
    ⟨Fin 2,inferInstance,![.inr p,.inr q],fun v _ => objMem (v 0) (v 1),Form.member _ _⟩
  have e : objMem (D.dst p) (D.dst q) ↔ D.Large {s | objMem (D.src (s p)) (D.src (s q))} :=
    D.criterion h c
  simpa only [b.source,b.target] using e

noncomputable def presentation (b : D.OrderedByMem) (h : Strong a.val) :
    GenLos.Pres Ω (P → Ω) (Finset P) P where
  Agr := Agree
  agr_mono := fun l r _ u => r _ (l u)
  agr_symm := fun r _ u => (r _ u).symm
  AE := D.Large
  ae_mono := Large.mono
  ae_inter := Large.inter
  ae_univ := D.large_univ
  dich := D.decided h
  fusion := fusion h
  val p s := s p
  sup p := {p}
  val_congr := fun p {_ _} r => r p (Finset.mem_singleton_self _)
  lt_iff_ae := b.lt_large h
  eq_iff_ae := D.eq_large h
  ofFn F g := (D.has_coordinate h F g).choose
  val_ofFn := fun {F g} => (D.has_coordinate h F g).choose_spec
  ne := inferInstance

end Carrier


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.eq_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.const_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.OrderedByMem.lt_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.presentation
