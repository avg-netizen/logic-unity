import LogicUnity.CrossRepo.JointPinsRankProbeAction

/-!
# One membership relation per critical cut

All actual embeddings on the fixed rank are separated by this family,
together with the action on ground names. The cuts come from any one
reference generator.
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

variable (z : (universeAlgebra ho).A)

theorem orbit_names (n : ℕ) :
    ∃ c, Names (kappa A z (n+1)) (kappa A z n) c := by
  have l : kappa A z n < (A).crit (uWord A z (n+1)) := by
    rw [crit_uWord]
    exact kappa_lt_succ A z n
  have t : 0 < (kappa A z n).val := by
    rw [←crit_uWord]
    exact Strong.positive (a:=(uWord A z n).val) (uWord A z n).prop
  rw [←crit_uWord A z (n+1)]
  exact names_of_crit _ l t

theorem one_relation :
    ∃ R : ∀ n : ℕ, Set.Iio (kappa A z (n+1)) → Set.Iio (kappa A z (n+1)) → Prop,
      ∀ u v : Ar, u = v ↔
        (∀ i, (A).act u i = (A).act v i) ∧
        ∀ n p q, Probe u (kappa A z (n+1)) (R n) p q ↔ Probe v (kappa A z (n+1)) (R n) p q := by
  choose c h using orbit_names z
  refine ⟨fun n => Edges _ (c n),?_⟩
  intro u v
  refine ⟨by rintro rfl; exact ⟨fun _ => rfl,fun _ _ _ => Iff.rfl⟩,?_⟩
  rintro ⟨a,b⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨n,m⟩ := orbit_cofinal z ⟨x.val.rank,mem_vonNeumann.mp x.prop⟩
  exact (h n).recover u v (b n) (fun i => a i.val) x (rank_lt.mpr m)

theorem binary_recovery (u v : Ar) :
    u = v ↔ ∀ n : ℕ, ∀ R p q, Probe u (kappa A z (n+1)) R p q ↔
      Probe v (kappa A z (n+1)) R p q := by
  refine ⟨by rintro rfl; exact fun _ _ _ _ => Iff.rfl,fun h => ?_⟩
  obtain ⟨R,T⟩ := one_relation z
  refine (T u v).mpr ⟨?_,fun n => h n (R n)⟩
  intro i
  obtain ⟨n,r⟩ := orbit_cofinal z i
  let j : Set.Iio (kappa A z (n+1)) := ⟨i,r.trans (kappa_lt_succ A z _)⟩
  exact (probe_single v _ j _).mp ((h n _ _ _).mp ((probe_single u _ j _).mpr rfl))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.orbit_names
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.one_relation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.binary_recovery
