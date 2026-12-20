import LogicUnity.CrossRepo.JointPinsRankSmall

/-!
# Order types of represented levels

For a cut g and map f, a level is represented when it is read from
f(u) at v for two objects u,v in the cut. At a strictly smaller cut d
the whole order type of such levels fits strictly below g if g is
the critical level of a strong arrow.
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

def ReprSet (d : Set.Iio o) (f : Space o → Space o) :=
  {i : Set.Iio o | ∃ x y, objMem x (levels o d) ∧ objMem y (levels o d) ∧
    read (f x) y = levels o i}

noncomputable def measureOf (d : Set.Iio o) (f : Space o → Space o) :=
  Ordinal.type (α:=ReprSet d f) (· < ·)

theorem pair_inj_code (ho : IsSuccPrelimit o) {x y u v : Space o} :
    couple ho x y = couple ho u v → x = u ∧ y = v := by
  intro h
  have t := pair_inj.mp (show pair x.val y.val = pair u.val v.val from congrArg Subtype.val h)
  exact ⟨Subtype.ext t.1,Subtype.ext t.2⟩

theorem pair_mem (ho : IsSuccPrelimit o) (l : objMem x (levels o i)) (m : objMem y (levels o i))
    (u : succ (succ i.val) < j.val) : objMem (couple ho x y) (levels o j) :=
  rank_lt.mpr ((pair_bound (rank_lt.mp l).le (rank_lt.mp m).le).trans_lt u)

theorem room (u : d < g) (b : IsSuccPrelimit g.val) :
    ∃ i : Set.Iio o, succ (succ d.val) < i.val ∧ i < g := by
  have h : succ (succ (succ d.val)) < g.val := b.succ_lt (b.succ_lt (b.succ_lt u))
  exact ⟨⟨_,h.trans g.prop⟩,lt_succ _,h⟩

theorem names_inject (ho : IsSuccPrelimit o) (f : Space o → Space o)
    (u : succ (succ d.val) < i.val) :
    ∃ e : ReprSet d f → Cut i, Function.Injective e := by
  have s (k : ReprSet d f) : ∃ x y, objMem x (levels o d) ∧ objMem y (levels o d) ∧
      read (f x) y = levels o k.val := k.prop
  choose x y hx hy w using s
  refine ⟨fun k => ⟨_,pair_mem ho (hx k) (hy k) u⟩,?_⟩
  intro p q t
  obtain ⟨lx,ly⟩ := pair_inj_code ho (congrArg Subtype.val t)
  apply Subtype.ext
  apply (levels o).injective
  rw [←w,←w,lx,ly]

theorem Strong.small (h : Strong a.val) (u : d < firstMove a) (f : Space o → Space o) :
    measureOf d f < Ordinal.type (α:=Set.Iio (firstMove a)) (· < ·) := by
  classical
  obtain ⟨i,l,v⟩ := room u h.prelimit
  obtain ⟨e,w⟩ := names_inject ho f l
  by_contra! k
  obtain ⟨r⟩ := Ordinal.type_le_iff'.mp k
  letI : Nonempty (Set.Iio (firstMove a)) := ⟨d,u⟩
  have m : Function.Injective (e ∘ r) := w.comp r.injective
  exact h.no_surjection v _ (Function.leftInverse_invFun m).surjective

theorem Strong.compress (h : Strong a.val) (u : d < firstMove a) (f : Space o → Space o) :
    ∃ (t : Set.Iio o) (r : ReprSet d f → Set.Iio o), t < firstMove a ∧
      StrictMono r ∧ ∀ x, r x < t := by
  obtain ⟨r⟩ := Ordinal.type_lt_iff.mp (h.small u f)
  refine ⟨r.top.val, fun x => (r x).val, r.top.prop,?_, fun x => r.lt_top x⟩
  exact fun _ _ l => r.map_rel_iff.mpr l

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.names_inject
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.compress
