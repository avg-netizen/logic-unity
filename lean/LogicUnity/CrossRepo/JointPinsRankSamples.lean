import LogicUnity.CrossRepo.JointPinsRankCarrier

/-!
# Countable fusion for the bounded presentation

Evaluate every requested target level at a fixed natural label of
one graph. Pull all the resulting tests on the graph back together.
The extra membership tests ensure that the resulting values decode
to points in the domain, even for points outside the image.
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

theorem enumerate [Nonempty P] (c : ℕ → Frame o P) :
    ∃ g : ℕ → P, ∀ n, (c n).Support ⊆ Set.range g := by
  let p := Classical.arbitrary P
  let S := ⋃ n, (c n).Support
  have k : S.Countable := Set.countable_iUnion fun n => (c n).finite_support.countable
  obtain ⟨g,w⟩ := (k.insert p).exists_eq_range (Set.insert_nonempty ..)
  exact ⟨g,fun n => w ▸ (Set.subset_iUnion _ n).trans (Set.subset_insert p S)⟩

def inDom (b : Space o) (p : P) : Frame o P :=
  ⟨Fin 2,inferInstance,![.inr p,.inl b],fun x _ => objMem (x 0) (x 1),Form.member _ _⟩

theorem samples (h : Strong a.val) (c : ℕ → Frame o P) (m : ∀ n, (c n).Holds a.val D.dst)
    (g : ℕ → P) (w : ∀ n, (c n).Support ⊆ Set.range g) :
    ∃ x, ∀ n, (c n).Holds id (read x ∘ (h.slot ∘ Function.invFun g)) ∧
      objMem (read x (h.slot (Function.invFun g (g n)))) D.dom := by
  let e := Function.invFun g
  let t := h.slot ∘ e
  let q := fun n => (c n).join (inDom D.dom (g n))
  let i : Set.Iio o := ⟨(a.val D.dom).val.rank,mem_vonNeumann.mp (a.val D.dom).prop⟩
  obtain ⟨y,b⟩ := h.sequence i (D.dst ∘ g)
    (fun n => (rank_lt_of_mem (D.dst_mem (g n))).le)
  obtain ⟨d,l⟩ := Horizon.covers a y
  rw [point_index] at l
  have r : ∀ p ∈ Set.range g, (read y ∘ t) p = D.dst p := by
    intro p u
    exact (b (e p)).trans (congrArg D.dst (Function.invFun_eq u))
  have f (n) : (q n).Holds a.val (read y ∘ t) := by
    refine ⟨((c n).agree (fun p u => r p (w n u)) a.val).mpr (m n),?_⟩
    change objMem ((read y ∘ t) (g n)) (a.val D.dom)
    rw [r _ (Set.mem_range_self n)]
    exact D.dst_mem _
  exact h.pull_tests d (fun n x => (q n).Holds id (read x ∘ t)) (y:=y) fun n =>
    (h.frame_mem d l (q n) t (fun _ => h.slot_fixed _)).mpr (f n)

theorem realize [Nonempty Ω] [Nonempty P] (h : Strong a.val)
    (c : ℕ → Frame o P) (m : ∀ n, (c n).Holds a.val D.dst) :
    ∃ s : P → Ω, ∀ n, (c n).Holds id (D.src ∘ s) := by
  obtain ⟨g,w⟩ := enumerate c
  obtain ⟨x,u⟩ := samples h c m g w
  let z := read x ∘ (h.slot ∘ Function.invFun g)
  let s := Function.invFun D.src ∘ z
  refine ⟨s,fun n => ((c n).agree ?_ id).mp (u n).1⟩
  intro p t
  obtain ⟨i,rfl⟩ := w n t
  exact (Function.invFun_eq ((D.source _).mp (u i).2)).symm

theorem fusion [Nonempty Ω] [Nonempty P] (h : Strong a.val) (T : ℕ → Set (P → Ω))
    (m : ∀ n, D.Large (T n)) :
    ∃ s, ∀ n, s ∈ T n := by
  choose c k r using m
  obtain ⟨s,p⟩ := realize h c k
  exact ⟨s,fun n => r n s (p n)⟩

end Carrier


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.enumerate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.samples
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.realize
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.fusion
