import LogicUnity.CrossRepo.JointPinsRankRecognize

/-!
# The rank algebra supports all first-order tests on the lower rank

Application is closed under preservation of every formula with the
definable hierarchy predicate. This uses the bounded code of the map
on one level containing the whole tuple.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon

variable {f : Space o → Space o}

def Strong (f : Space o → Space o) : Prop :=
  ∀ {ι : Type} [Finite ι] {R : (ι → Space o) → Prop},
    Visible R → ∀ v, R v ↔ R (f ∘ v)

theorem Form.visible {R : (I → Space o) → (Unit → Universe o) → Prop}
    (h : Form R) : Visible (fun v => R v (fun _ => hierarchy o)) := by
  refine ⟨fun L v => R v (fun _ => L),?_,rfl⟩
  intro I J a
  exact h.rename Sum.inr (fun _ => a)

theorem Strong.form (k : Strong f) [Finite I] {R : (I → Space o) → (Unit → Universe o) → Prop}
    (h : Form R) (x : I → Space o) :
    R x (fun _ => hierarchy o) ↔ R (f ∘ x) (fun _ => hierarchy o) :=
  k h.visible x

variable (ho : IsSuccPrelimit o)

theorem Strong.logical (k : Strong f) : (horizon ho).Logical f :=
  fun t x => k (visible ho t) x

include ho in
theorem rank_strong (e : RankEmbedding o) : Strong e :=
  fun h x => (h.plain ho).transfer e x

theorem Strong.fix (k : Strong f) {x : Space o}
    (h : ∀ i : Set.Iio o, i.val ≤ x.val.rank → f (levels o i) = levels o i) :
    f x = x := by
  let i : Set.Iio o := ⟨x.val.rank,mem_vonNeumann.mp x.prop⟩
  have s : objSub (f x) (f (levels o i)) :=
    (k.form (Form.sub (0 : Fin 2) 1) ![x,levels o i]).mp
      ((sub_iff ..).mpr (subset_vonNeumann_self _))
  rw [h i le_rfl] at s
  apply obj_ext
  intro y
  have m : objMem y x ↔ objMem (f y) (f x) := k.form (Form.member (0 : Fin 2) 1) ![y,x]
  constructor
  · intro t
    have v : y.val.rank < x.val.rank := mem_vonNeumann.mp (s y t)
    exact m.mpr (by rw [Strong.fix k (x:=y) (fun j l => h j (l.trans v.le))]; exact t)
  intro t
  have v : y.val.rank < x.val.rank := rank_lt_of_mem t
  have w := m.mp t
  rwa [Strong.fix k (x:=y) (fun j l => h j (l.trans v.le))] at w
termination_by x.val.rank
decreasing_by all_goals exact v

def MovesObject (e : RankEmbedding o) := ∃ x, e x ≠ x

theorem moved (e : RankEmbedding o) (h : MovesObject e) : (horizon ho).Moves e := by
  by_contra t
  obtain ⟨x,u⟩ := h
  exact u (Strong.fix (rank_strong ho e) fun i _ => Classical.byContradiction fun w => t ⟨i,w⟩)

def baseArrow (e : RankEmbedding o) (h : MovesObject e) : (horizon ho).Arrow :=
  ⟨e,Strong.logical ho (rank_strong ho e),moved ho e h⟩

variable {ho} {a b : (horizon ho).Arrow}

theorem Strong.product (u : Strong a.val) (v : Strong b.val) (p : Product a b f) :
    Strong f := by
  intro ι fin R r z
  let H := horizon ho
  haveI : Nonempty (Set.Iio o) := ⟨firstMove a⟩
  choose m t using fun i => Horizon.covers a (z i)
  obtain ⟨j,w⟩ := (Set.finite_range m).bddAbove
  have l (i : ι) : H.inside (z i) (H.point (Horizon.index a j)) :=
    H.increasing ((Horizon.index_strict a).monotone (w (Set.mem_range_self i))) (t i)
  obtain ⟨c,d⟩ := code b j
  have h : H.Pass R (H.point j) c := by
    intro q y
    have e : H.eval c ∘ q = b.val ∘ q := funext fun i => d _ (y i)
    rw [e]
    exact v r _
  have g : H.Pass R (a.val (H.point j)) (a.val c) :=
    (u (r.pass ho) ![H.point j,c]).mp h
  rw [←point_index] at g
  have e : H.eval (a.val c) ∘ z = f ∘ z := funext fun i => p _ _ d _ (l i)
  rw [←e]
  exact g _ l

theorem Strong.dot (u : Strong a.val) (v : Strong b.val) :
    Strong (Horizon.dot a b).val :=
  u.product v (represented a b)

open RealizeAbstractTables LaverFBridge

theorem Strong.term (u : Strong a.val) (t : LTerm) :
    Strong (RealizeAbstractTables.term (Horizon.algebra (horizon ho)) a t).val := by
  induction t with
  | gen => exact u
  | dot p q hp hq => exact Strong.dot hp hq

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_strong
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.moved
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.baseArrow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.product
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.dot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.term
