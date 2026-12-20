import LogicUnity.CrossRepo.JointPinsWellorderCoreScale

/-!
# The states below the next critical point
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}


open Cardinal

theorem states_at (n : ℕ) : #({x : State O // FitsUnder (κ n) x}) ≤ #(Set.Iio (κ n)) := by
  let e := fun i : ℕ =>
    (⟨⟨i,(natCast_lt_omega0 i).trans ((omega_kappa z n).trans (κ n).prop)⟩,
      (natCast_lt_omega0 i).trans (omega_kappa z n)⟩ : Set.Iio (κ n))
  have m : Function.Injective e := by
    intro i k l
    have u : (i : Ordinal.{u}) = k := congrArg (fun x : Set.Iio (κ n) => x.val.val) l
    exact_mod_cast u
  letI := Infinite.of_injective e m
  let g : Set.Iio (κ n) ↪o O := OrderEmbedding.ofStrictMono Subtype.val (fun _ _ t => t)
  have s (x : {x : State O // FitsUnder (κ n) x}) : ∃ y, Limit.map g y = x.val :=
    Limit.in_image g _ (fun a w => ⟨⟨a,x.prop a w⟩,rfl⟩)
  choose r w using s
  have p : Function.Injective r := fun a b t =>
    Subtype.ext ((w _).symm.trans ((congrArg (Limit.map g) t).trans (w _)))
  refine (mk_le_of_injective p).trans_eq ?_
  change #(Finset (Set.Iio (κ n)) × ℕ) = _
  rw [mk_prod,mk_nat,Cardinal.lift_aleph0,Cardinal.lift_id',mk_finset_of_infinite,
    mk_mul_aleph0_eq]

theorem below_crit_size (t : d < (A).crit z) :
    ¬#(Set.Iio ((A).crit z)) ≤ #(Set.Iio d) := by
  classical
  rintro ⟨g⟩
  let e := fun i : Set.Iio ((A).crit z) =>
    (⟨_,level_lt.mpr (g i).prop⟩ : Cut d)
  have m : Function.Injective e := by
    intro i k h
    exact g.injective (Subtype.ext ((levels o).injective (congrArg Subtype.val h)))
  letI : Nonempty (Set.Iio ((A).crit z)) := crit_nonempty z
  have v : Function.Surjective (Function.invFun e) := Function.invFun_surjective m
  exact Strong.no_surjection (a:=z.val) z.prop t _ v

theorem states_small (n : ℕ) :
    #({x : State O // FitsUnder (κ n) x}) < #(Set.Iio (κ (n+1))) := by
  apply (states_at z n).trans_lt
  rw [←crit_uWord A z (n+1)]
  exact lt_of_not_ge (below_crit_size _ (by rw [crit_uWord]; exact kappa_lt_succ A z n))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.states_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.states_small
