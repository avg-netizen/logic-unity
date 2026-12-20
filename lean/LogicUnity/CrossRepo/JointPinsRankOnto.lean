import LogicUnity.CrossRepo.JointPinsRankEncode

/-!
# Surjectivity on any fixed domain with a universal coloring

Apply the moved coloring condition to the embedding itself, coded
on the fixed set. Lift the resulting sequence of image points back
to a bounded source sequence. Its color maps to the requested color.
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

variable [Nonempty X]

theorem surjective (h : Strong a.val) (fixed : a.val D.dom = D.dom)
    (f : X ↪ X) (acts : ∀ x, a.val (D.src x) = D.src (f x))
    (col : ∃ c : (ℕ → X) → X, Universal X c) : Function.Surjective f := by
  classical
  let d : Set.Iio o := ⟨D.dom.val.rank,mem_vonNeumann.mp D.dom.prop⟩
  obtain ⟨g,m,e⟩ := D.store d f (fun x => rank_lt.mpr (rank_lt_of_mem (D.src_mem x)))
  obtain ⟨b,bound⟩ := sequence_code h D.dom
  obtain ⟨c,u,v⟩ := D.encode h col b
  have z := map_palette h u
  rw [fixed,h.below (show h.omegaIndex < firstMove a from h.above_omega)] at z
  intro y
  obtain ⟨t,w,r⟩ := z g m _ (D.src_mem y)
  have pull (n : ℕ) : ∃ x, read t (h.slot n) = a.val (D.src x) := by
    obtain ⟨q,l,p⟩ := w (h.slot n) (in_hierarchy.mpr ⟨_,rfl⟩) (h.slot_lt n)
    obtain ⟨x,rfl⟩ := (D.source q).mp l
    exact ⟨x,p.trans ((e x).trans (acts x).symm)⟩
  choose x l using pull
  obtain ⟨q,tq,k⟩ := bound (D.src ∘ x) (fun i => D.src_mem _)
  have inside : objMem (a.val q) (a.val (levels o b)) :=
    (h.form (Form.member (0 : Fin 2) 1) ![q,levels o b]).mp tq
  have same (i) (v : belongs (hierarchy o) i) (t' : objMem i (levels o h.omegaIndex)) :
      read t i = read (a.val q) i := by
    obtain ⟨n,rfl⟩ := h.slot_of v t'
    have q' : read (a.val q) (a.val (h.slot n)) = a.val (read q (h.slot n)) :=
      Horizon.Logical.value a.prop.1 _ _
    rw [h.slot_fixed,k] at q'
    exact (l n).trans q'.symm
  have p := r (a.val q) inside same
  obtain ⟨i,b'⟩ := v q tq
  have eq : read (a.val c) (a.val q) = a.val (read c q) :=
    Horizon.Logical.value a.prop.1 _ _
  rw [eq,b',acts] at p
  exact ⟨i,D.src.injective p⟩

end Carrier

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.surjective
