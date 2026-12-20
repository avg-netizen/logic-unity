import LogicUnity.CrossRepo.JointPinsRankPairLabels

/-!
# The pairing has a unique extension on the target order

Every binary function has an almost-everywhere representative.
For the pairing function, samples force the same order on every
pair of target arguments. Both inverse coordinates also lift.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace PairOrder
open GenLos CompletionLos
variable {α β X D : Type*} [LinearOrder α] [LinearOrder β]
variable [SemilatticeSup D] [OrderBot D]
variable (E : Pres α X D β)
local instance [WellFoundedLT α] : WellFoundedRelation α := ⟨(· < ·),wellFounded_lt⟩

def Ordered (f : α × α → α) :=
  Function.Surjective f ∧ ∀ p q, f p < f q ↔ Precedes p q

theorem Ordered.unique [WellFoundedLT α] {f g : α × α → α}
    (h : Ordered f) (k : Ordered g) (p : α × α) : f p = g p := by
  rcases lt_trichotomy (f p) (g p) with l|l|l
  · obtain ⟨q,e⟩ := k.1 (f p)
    have t : f q < f p := (h.2 q p).mpr ((k.2 q p).mp (e.trans_lt l))
    exact (t.ne ((Ordered.unique h k q).trans e)).elim
  · exact l
  obtain ⟨q,e⟩ := h.1 (g p)
  have t : f q < f p := e.trans_lt l
  have m : g q < g p := (k.2 q p).mpr ((h.2 q p).mp t)
  exact (m.ne ((Ordered.unique h k q).symm.trans e)).elim
termination_by f p
decreasing_by all_goals exact t

theorem unary (g : α → α) (i : β) :
    ∃ j, E.AE {s | E.val j s = g (E.val i s)} := by
  refine ⟨E.ofFn (E.sup i) (fun s => g (E.val i s)),E.val_ofFn ?_⟩
  exact fun _ _ t => congrArg g (E.val_congr i t)

theorem binary (g : α × α → α) (p : β × β) :
    ∃ j, E.AE {s | E.val j s = g (sample (E.val · s) p)} := by
  refine ⟨E.ofFn (E.sup p.1 ⊔ E.sup p.2) (fun s => g (sample (E.val · s) p)),
    E.val_ofFn ?_⟩
  intro s t h
  apply congrArg g
  exact Prod.ext (E.val_congr _ (E.agr_mono le_sup_left h))
    (E.val_congr _ (E.agr_mono le_sup_right h))

theorem promote (e : (@Precedes α _) ≃r (fun i j : α => i < j)) :
    ∃ f : β × β → β, Ordered f ∧ ∀ p, E.AE {s | E.val (f p) s = e (sample (E.val · s) p)} := by
  choose f h using binary E e
  refine ⟨f,⟨?_,?_⟩,h⟩
  · intro i
    obtain ⟨j,t⟩ := unary E (fun x => (e.symm x).1) i
    obtain ⟨k,w⟩ := unary E (fun x => (e.symm x).2) i
    refine ⟨(j,k),(E.eq_iff_ae _ _).mpr (((h (j,k)).inter (t.inter w)).mono ?_)⟩
    rintro s ⟨r,a,b⟩
    exact r.trans ((congrArg e (show sample (E.val · s) (j,k) = e.symm (E.val i s)
      from Prod.ext a b)).trans (e.apply_symm_apply _))
  intro p q
  obtain ⟨s,r,l,m,t⟩ := ((E.pair_ae (f p) (f q)).inter ((h p).inter ((h q).inter
    (E.mono_ae [p.1,p.2,q.1,q.2])))).nonempty
  have e' : f p < f q ↔ E.val (f p) s < E.val (f q) s := r
  rw [show E.val (f p) s = _ from l, show E.val (f q) s = _ from m] at e'
  exact e'.trans (e.map_rel_iff.trans (sample_iff p q t).symm)

end PairOrder

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.Ordered.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.unary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.binary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.promote
