import LogicUnity.CrossRepo.JointPinsRankJoint

/-!
# Comparing two presentations along inclusion

For large conditions at two nested cuts there are samples satisfying
both conditions which agree on any specified countable set of the
lower positions.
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

open GenLos SubtleOmega
local notation "Ft" => SubtleOmega.Fact
variable {d b : Set.Iio o}


variable [Nonempty (Set.Iio d)] [Nonempty (Set.Iio (Horizon.index a d))]
local notation "U" => Set.Iio d
local notation "V" => Set.Iio (Horizon.index a d)

local notation "j" => Horizon.index a
local notation "U'" => Set.Iio b
local notation "V'" => Set.Iio (Horizon.index a b)
variable [Nonempty (Set.Iio b)] [Nonempty (Set.Iio (Horizon.index a b))]

def Frame.relabel {P Q : Type*} (c : Frame o P) (g : P → Q) : Frame o Q :=
  ⟨c.I,c.fin,Sum.map id g ∘ c.arg,c.test,c.legal⟩

theorem Frame.holds_relabel {P Q : Type*} (c : Frame o P) (g : P → Q)
    (f : Space o → Space o) (x : Q → Space o) :
    (c.relabel g).Holds f x ↔ c.Holds f (x ∘ g) := by
  have e : Sum.elim f x ∘ (c.relabel g).arg = Sum.elim f (x ∘ g) ∘ c.arg := by
    funext i
    simp only [relabel,Function.comp_apply]
    cases c.arg i <;> rfl
  unfold Holds
  rw [e]
  rfl

def widen (l : d ≤ b) (p : V) : V' :=
  ⟨p.val,p.prop.trans_le ((Horizon.index_strict a).monotone l)⟩

omit [Nonempty (Set.Iio (Horizon.index a d))] in
theorem Strong.compatible (h : Strong a.val) (l : d ≤ b)
    (F : Set (V)) (k : F.Countable) {T : Set (V → U)} {R : Set (V' → U')}
    (m : (h.initial d).Large T) (u : (h.initial b).Large R) :
    ∃ s ∈ T, ∃ t ∈ R, ∀ p ∈ F, (s p).val = (t (widen (a:=a) l p)).val := by
  classical
  obtain ⟨c,y,z⟩ := m
  let f := widen (a:=a) l
  let S := F ∪ c.Support
  letI : Countable S := (k.union c.finite_support.countable).to_subtype
  let A := fun p : S => {t : V' → U' | (t (f p)).val < d}
  let B := {t : V' → U' | c.Holds id ((h.initial b).src ∘ t ∘ f)}
  have w : (h.initial b).Large B := by
    refine ⟨c.relabel f,(c.holds_relabel _ _ _).mpr y,fun t e => ?_⟩
    exact (c.holds_relabel f id ((h.initial b).src ∘ t)).mp e
  let C := Sum.elim (fun _ : Unit => R ∩ B) A
  have q (i) : (h.pres b).AE (C i) := by
    rcases i with i|p
    · exact u.inter w
    refine ⟨Carrier.inDom (levels o d) (f p),?_,fun t v => ?_⟩
    · change objMem (levels o p.val.val) (a.val (levels o d))
      rw [←show levels o (j d) = a.val (levels o d) from point_index a d]
      exact level_lt.mpr p.val.prop
    exact level_lt.mp v
  obtain ⟨t,r⟩ := (h.pres b).fusion' C q
  obtain ⟨v,y⟩ := r (.inl ())
  let s := fun p : V => if i : p ∈ S then
    (⟨(t (f p)).val,r (.inr ⟨p,i⟩)⟩ : U) else Classical.arbitrary _
  have e (p) (i : p ∈ S) : (s p).val = (t (f p)).val := by simp [s,i]
  refine ⟨s,z s ((c.agree ?_ id).mp y),t,v,fun p i => e p (.inl i)⟩
  intro p i
  exact congrArg (levels o) (e p (.inr i)).symm

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Frame.holds_relabel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.compatible
