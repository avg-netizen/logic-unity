import LogicUnity.CrossRepo.JointPinsRankFullNames

/-!
# Unary data as the actual image of a subset of levels

All unary data at b are fixed by the map on objects of rank at most b.
In particular every smaller carrier's unary data are fixed too.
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

noncomputable def subsetCode (b : O) (S : Set (Set.Iio b)) :=
  before b fun x => ∃ i ∈ S, ground b i = x

theorem subsetCode_mem (b : O) (S : Set (Set.Iio b)) (i : Set.Iio b) :
    objMem (ground b i) (subsetCode b S) ↔ i ∈ S := by
  rw [subsetCode,mem_before]
  exact ⟨fun ⟨_,j,m,e⟩ => (ground b).injective e ▸ m,
    fun h => ⟨level_lt.mpr i.prop,i,h,rfl⟩⟩

theorem unary_image (u : Ar) (b : O) [Nonempty (Set.Iio b)]
    (S : Set (Set.Iio b)) (p : O) : UnaryProbe u b S p ↔
      p < (A).act u b ∧ objMem (levels o p) (u.val.val (subsetCode b S)) := by
  have w (i : Set.Iio ((A).act u b)) : UnaryProbe u b S i.val ↔
      objMem (levels o i.val) (u.val.val (subsetCode b S)) := by
    letI : Nonempty (Set.Iio (Horizon.index u.val b)) := ⟨i⟩
    let t := Carrier.inDom (subsetCode b S) i
    let D := Strong.initial (a:=u.val) u.prop b
    have a : {s | t.Holds id (D.src ∘ s)} =
        {s : Set.Iio (Horizon.index u.val b) → Set.Iio b | s i ∈ S} :=
      Set.ext fun s => subsetCode_mem b S (s i)
    have r := D.criterion u.prop t
    exact (probe_at u b (fun x _ => x ∈ S) i i).trans
      (r.trans (iff_of_eq (congrArg D.Large a))).symm
  constructor
  · rintro ⟨i,j,rfl,e,m⟩
    exact ⟨i.prop,(w i).mp ⟨i,j,rfl,e,m⟩⟩
  rintro ⟨l,r⟩
  exact (w ⟨p,l⟩).mpr r

theorem EqualBelow.unary (h : EqualBelow d u v) (l : b < d)
    (S : Set (Set.Iio b)) (p : O) : UnaryProbe u b S p ↔ UnaryProbe v b S p := by
  cases isEmpty_or_nonempty (Set.Iio b) with
  | inl e =>
    have no (a : Ar) : ¬UnaryProbe a b S p := by
      rintro ⟨j,_,_,_,_⟩
      have t : 0 < ((A).crit a).val := Strong.positive (a:=a.val) a.prop
      have k : b < (A).crit a :=
        lt_of_not_ge (fun r => e.false ⟨⟨0,t.trans ((A).crit a).prop⟩,
          (show (⟨0,t.trans ((A).crit a).prop⟩ : O) < (A).crit a from t).trans_le r⟩)
      exact e.false ⟨j.val,lt_of_lt_of_eq j.prop ((A).crit_fix a b k)⟩
    exact iff_of_false (no _) (no _)
  | inr e =>
    have m : objMem (subsetCode b S) (levels o d) :=
      rank_lt.mpr ((rank_before _ _).trans_lt l)
    rw [unary_image,unary_image,h.act l,h _ m]

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.subsetCode_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.unary_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.EqualBelow.unary
