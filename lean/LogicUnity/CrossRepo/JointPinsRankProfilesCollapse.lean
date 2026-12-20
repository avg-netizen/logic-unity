import LogicUnity.CrossRepo.JointPinsRankProfilesPairs

/-!
# Decoding a single row of proposed unary answers

The target cut and pairing are recoverable from the data. Decorate
the encoded membership graph by its sets of predecessors. Such a
decoration, if it exists, is unique even for a list with repetitions.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Profiles
open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
variable {u v : Self ho} {n m : ℕ}

variable {b a : Set.Iio o}

structure Key (b : O) where
  c : Space o
  cover : Names b b c
  pairs : PairOrder.Bijection b

theorem keys (u : Ar) : Nonempty (Key ((A).crit u)) := by
  obtain ⟨c,k⟩ := full_names u
  obtain ⟨e⟩ := PairOrder.at_critical u
  exact ⟨⟨c,k,e⟩⟩

noncomputable def key (n : ℕ) : Key (κ n) := by
  apply Classical.choice
  rw [←crit_uWord]
  exact keys _

def Address (R : Row b) (a : O) := ∀ p, R Set.univ p ↔ p < a

theorem Address.unique {R : Row b} {a' : O} (t : Address R a) (r : Address R a') : a = a' :=
  le_antisymm (not_lt.mp fun s => (lt_irrefl a') ((r a').mp ((t a').mpr s)))
    (not_lt.mp fun s => (lt_irrefl a) ((t a).mp ((r a).mpr s)))

def Decorates {T : Type*} (r : T → T → Prop) (v : T → Space o) :=
  ∀ i x, objMem x (v i) ↔ ∃ j, r j i ∧ v j = x

theorem Decorates.unique {T : Type*} {r : T → T → Prop} {v w : T → Space o}
    (l : Decorates r v) (m : Decorates r w) (i : T) : v i = w i := by
  apply obj_ext
  intro x
  rw [l,m]
  constructor
  · rintro ⟨j,t,rfl⟩
    have p : objMem (v j) (v i) := (l i _).mpr ⟨j,t,rfl⟩
    exact ⟨j,t,(Decorates.unique l m j).symm⟩
  rintro ⟨j,t,rfl⟩
  have p : objMem (v j) (v i) := (l i _).mpr ⟨j,t,rfl⟩
  exact ⟨j,t,Decorates.unique l m j⟩
termination_by (v i).val.rank
decreasing_by all_goals exact rank_lt_of_mem p

def network (K : Key b) (R : Row b) (f : Set.Iio a × Set.Iio a → Set.Iio a)
    (j i : Set.Iio a) :=
  R (PairOrder.code K.pairs (Edges b K.c)) (f (j,i)).val

def Value (K : Key b) (R : Row b) (x y : Space o) :=
  ∃ a : O, Address R a ∧ ∃ f : Set.Iio a × Set.Iio a → Set.Iio a,
    PairOrder.Ordered f ∧ ∃ v : Set.Iio a → Space o, Decorates (network K R f) v ∧
      ∀ t, objMem t y ↔ ∃ i, R (selected b K.c x) i.val ∧ v i = t

theorem Value.unique {K : Key b} {R : Row b} {x y w : Space o}
    (t : Value K R x y) (r : Value K R x w) : y = w := by
  obtain ⟨a,l,f,m,v,p,q⟩ := t
  obtain ⟨a',l',f',m',v',p',q'⟩ := r
  obtain rfl := l.unique l'
  have e : f = f' := funext (m.unique m')
  subst f'
  have d : v = v' := funext (p.unique p')
  subst v'
  exact obj_ext fun x => (q x).trans (q' x).symm

end Profiles

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.keys
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.Address.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.Decorates.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.Value.unique
