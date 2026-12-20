import LogicUnity.CrossRepo.JointPinsRankSingleProbe

/-!
# Single-coordinate recovery for genuine rank embeddings

Use the full set of literal ordinal labels. At each cut one subset
suffices if the ordinal action is known. With no action supplied,
singleton tests at those cuts recover it.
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

namespace PairOrder

theorem reduce [Nonempty (Set.Iio b)] (e : Bijection b)
    (k : (A).act u b = (A).act v b) (R : Set.Iio b → Set.Iio b → Prop)
    (r : ∀ p, UnaryProbe u b (code e R) p ↔ UnaryProbe v b (code e R) p) (p q : O) :
    Probe u b R p q ↔ Probe v b R p q := by
  obtain ⟨f,a,s⟩ := read_single u e
  have t := read_single v e
  rw [←k] at t
  obtain ⟨g,l,z⟩ := t
  have h : g = f := funext (l.unique a)
  subst g
  rw [s,z]
  exact ⟨fun ⟨i,j,m,n,w⟩ => ⟨i,j,m,n,(r _).mp w⟩,fun ⟨i,j,m,n,w⟩ => ⟨i,j,m,n,(r _).mpr w⟩⟩

end PairOrder

variable (z : (universeAlgebra ho).A)

theorem one_subset :
    ∃ S : ∀ n : ℕ, Set (Set.Iio (kappa A z (n+1))),
      ∀ u v : Ar, u = v ↔
        (∀ i, (A).act u i = (A).act v i) ∧
        ∀ n p, UnaryProbe u (kappa A z (n+1)) (S n) p ↔
          UnaryProbe v (kappa A z (n+1)) (S n) p := by
  have t (n : ℕ) : Nonempty (PairOrder.Bijection (kappa A z (n+1))) := by
    rw [←crit_uWord]
    exact PairOrder.at_critical (uWord A z _)
  obtain ⟨R,l⟩ := one_relation z
  let e := fun n => Classical.choice (t n)
  refine ⟨fun n => PairOrder.code (e n) (R n),?_⟩
  intro u v
  refine ⟨by rintro rfl; exact ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩,?_⟩
  rintro ⟨a,h⟩
  refine (l u v).mpr ⟨a,?_⟩
  intro n
  letI : Nonempty (Set.Iio (kappa A z (n+1))) := ⟨⟨_,kappa_lt_succ A z n⟩⟩
  exact PairOrder.reduce (e n) (a _) _ (h n)

theorem unary_recovery (u v : Ar) :
    u = v ↔ ∀ n : ℕ, ∀ S p, UnaryProbe u (kappa A z (n+1)) S p ↔
      UnaryProbe v (kappa A z (n+1)) S p := by
  refine ⟨by rintro rfl; exact fun _ _ _ => Iff.rfl,fun h => ?_⟩
  obtain ⟨S,t⟩ := one_subset z
  refine (t u v).mpr ⟨?_,fun n => h n (S n)⟩
  intro i
  obtain ⟨n,r⟩ := orbit_cofinal z i
  let j : Set.Iio (kappa A z (n+1)) := ⟨i,r.trans (kappa_lt_succ A z _)⟩
  exact (probe_single v _ j _).mp ((h n {j} _).mp ((probe_single u _ j _).mpr rfl))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.reduce
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.one_subset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.unary_recovery
