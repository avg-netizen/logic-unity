import LogicUnity.CrossRepo.JointPinsRankProbeMembers

/-!
# Exact recovery at a single critical cut

At b equal to a critical point of any strong arrow, two embeddings
agree on all unary tests exactly when they agree on V at b + 1.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable {d b : Set.Iio o} {u v : Self ho} {c x : Space o}

theorem Names.exact_image [Nonempty (Set.Iio b)] (t : Names b d c)
    (e : PairOrder.Bijection b)
    (h : ∀ S p, UnaryProbe u b S p ↔ UnaryProbe v b S p)
    (m : x.val.rank ≤ d.val) : u.val.val x = v.val.val x := by
  have k := single_action h
  have a (p q : O) : Link ((A).act u b) (u.val.val c) p q ↔
      Link ((A).act v b) (v.val.val c) p q :=
    (probe_link u b c p q).symm.trans ((PairOrder.reduce e k _ (h _) p q).trans
      (probe_link v b c p q))
  have r (p : O) (l : p < (A).act u b) (s : p < (A).act v b) :
      read (u.val.val c) (levels o p) = read (v.val.val c) (levels o p) :=
    (t.move u).decode (t.move v) a p l s
  apply obj_ext
  intro y
  constructor
  · intro w
    obtain ⟨p,l,rfl⟩ := t.cover_image u m w
    have s := l.trans_eq k
    rw [r p l s]
    exact (unary_members v c x p s).mp ((h _ _).mp ((unary_members u c x p l).mpr w))
  intro w
  obtain ⟨p,s,rfl⟩ := t.cover_image v m w
  have l := s.trans_eq k.symm
  rw [←r p l s]
  exact (unary_members u c x p l).mp ((h _ _).mpr ((unary_members v c x p s).mpr w))

theorem unary_exact (z : Ar) (u v : Ar) :
    (∀ S p, UnaryProbe u ((A).crit z) S p ↔ UnaryProbe v ((A).crit z) S p) ↔
      ∀ x : Space o, x.val.rank ≤ ((A).crit z).val → u.val.val x = v.val.val x := by
  let b := (A).crit z
  letI : Nonempty (Set.Iio b) := crit_nonempty z
  obtain ⟨c,t⟩ := full_names z
  obtain ⟨e⟩ := PairOrder.at_critical z
  refine ⟨fun h _ => t.exact_image e h,fun h => ?_⟩
  let d : O := ⟨succ b.val,ho.succ_lt b.prop⟩
  have l : EqualBelow d u v :=
    fun x m => h x (le_of_lt_succ (rank_lt.mp m))
  exact l.unary (show b < d from lt_succ b.val)


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.exact_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.unary_exact
