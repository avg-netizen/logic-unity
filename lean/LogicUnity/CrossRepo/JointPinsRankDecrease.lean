import LogicUnity.CrossRepo.JointPinsRankCompare

/-!
# Strict descent of represented order types

This is the bounded part of Dougherty's argument as presented by
Dehornoy, Elementary embeddings and algebra, section 1.5. Instead
of assuming an inaccessible level we take any critical level of a
strong map. Only the left factor must send a smaller level across it.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a b : (horizon ho).Arrow}
variable {i j d g : Set.Iio o} {x y c : Space o}

theorem pair_below (ho : IsSuccPrelimit o) (l : objMem x (levels o g))
    (r : objMem y (levels o g)) (v : IsSuccPrelimit g.val) :
    objMem (couple ho x y) (levels o g) := by
  have h := max_lt (rank_lt.mp l) (rank_lt.mp r)
  exact rank_lt.mpr ((pair_bound (le_max_left ..) (le_max_right ..)).trans_lt
    (v.succ_lt (v.succ_lt h)))

theorem Strong.empty (h : Strong a.val) (w : i.val = 0) :
    a.val (levels o i) = levels o i := by
  have e : EmptyObj (levels o i) := by
    intro x
    rw [rank_lt,w]
    exact not_lt_of_ge zero_le
  exact empty_unique ((h.form (Form.empty ()) (fun _ => levels o i)).mp e) e

theorem Strong.image_mem (h : Strong a.val) (v : IsSuccPrelimit g.val) (l : j < g) :
    Horizon.index a j ∈ ReprSet g a.val := by
  let z : Set.Iio o := ⟨0,show 0 < o from (show 0 ≤ j.val from zero_le).trans_lt j.prop⟩
  let k : Set.Iio o := ⟨succ j.val,ho.succ_lt j.prop⟩
  have q : k < g := v.succ_lt l
  have w : j < k := lt_succ j.val
  have t : z ≤ j := (show 0 ≤ j.val from zero_le)
  obtain ⟨c,r,p⟩ := piece_code q q v (fun _ : Space o => levels o z)
    (fun _ => levels o j) (fun _ => level_lt.mpr (t.trans_lt w))
    (fun _ => level_lt.mpr w) (fun _ _ _ => rfl)
  refine ⟨c,levels o z,r,level_lt.mpr (t.trans_lt l),?_⟩
  have e : read (a.val c) (a.val (levels o z)) = a.val (read c (levels o z)) :=
    Horizon.Logical.value a.prop.1 c _
  rw [h.empty (i:=z) rfl, p c] at e
  exact e.trans (point_index a j).symm

variable {r : Space o} {f : Space o → Space o}

theorem LowerLabels.targets (v : IsSuccPrelimit g.val) (m : g ≤ i)
    (k : (horizon ho).Represents i c f)
    (w : objMem r (levels o g))
    (t : LowerLabels (hierarchy o) (levels o i) c (a.val r) (levels o j))
    (p : ReprSet g f) :
    ∃ q : ReprSet g a.val, q.val < j ∧
      Entry (levels o i) c (a.val r) (levels o p.val) (levels o q.val) := by
  obtain ⟨u,y,l,z,e⟩ := p.prop
  let x := couple ho u y
  have b : objMem u (levels o i) := rank_lt.mpr ((rank_lt.mp l).trans_le m)
  have b' : objMem y (levels o i) := rank_lt.mpr ((rank_lt.mp z).trans_le m)
  have p' : Entry (levels o i) c (a.val r) (levels o p.val) (read (a.val r) x) :=
    ⟨u,y,f u,x,b,b',k _ b,e,rfl,rfl⟩
  obtain ⟨hit,low⟩ := t.1 _ _ (in_hierarchy.mpr ⟨_,rfl⟩) p'
  obtain ⟨q,hq⟩ := in_hierarchy.mp hit
  rw [←hq] at low
  exact ⟨⟨q,r,x,w,pair_below ho l z v,hq.symm⟩,level_lt.mp low,by
    change Entry _ _ _ _ (levels o q)
    rw [hq]
    exact p'⟩

theorem LowerLabels.decreases (v : IsSuccPrelimit g.val) (m : g ≤ i)
    (k : (horizon ho).Represents i c f)
    (w : objMem r (levels o g)) (b : j ∈ ReprSet g a.val)
    (t : LowerLabels (hierarchy o) (levels o i) c (a.val r) (levels o j)) :
    measureOf g f < measureOf g a.val := by
  choose q l h using t.targets v m k w
  let z : ReprSet g a.val := ⟨j,b⟩
  let s : ReprSet g f → Set.Iio z := fun p => ⟨q p,l p⟩
  refine lt_of_le_of_lt ?_ (Ordinal.typein_lt_type (· < ·) z)
  rw [←Ordinal.type_Iio_lt]
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone s ?_⟩
  intro p p' u
  have e := t.2 _ _ _ _ (in_hierarchy.mpr ⟨_,rfl⟩) (in_hierarchy.mpr ⟨_,rfl⟩)
    (h p) (h p') (level_lt.mpr u)
  exact level_lt.mp e

theorem Strong.decrease {z : (horizon ho).Arrow}
    (h : Strong a.val) (k : Strong z.val) (b : (horizon ho).Arrow)
    (l : d < firstMove z) (v : firstMove z ≤ Horizon.index a d) :
    measureOf (firstMove z) (Horizon.dot a b).val < measureOf (firstMove z) a.val := by
  obtain ⟨c,e⟩ := Horizon.code b d
  obtain ⟨j,r,t,m,w⟩ := k.labels l e
  exact (h.transfer_labels w).decreases k.prelimit v (represented a b d c e) m
    (h.image_mem k.prelimit t)

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.image_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.LowerLabels.targets
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.LowerLabels.decreases
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.decrease
