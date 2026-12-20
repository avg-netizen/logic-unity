import LogicUnity.CrossRepo.JointPinsWellorderCoreCard

/-!
# The exact copy has the least possible cardinality at every critical index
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

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}

open Cardinal
local notation "γ" => RealizeAbstractTables.gamma A z


theorem many_below (n : ℕ) : Infinite (Set.Iio (κ n)) := by
  let e := fun i : ℕ =>
    (⟨⟨i,(natCast_lt_omega0 i).trans ((omega_kappa z n).trans (κ n).prop)⟩,
      (natCast_lt_omega0 i).trans (omega_kappa z n)⟩ : Set.Iio (κ n))
  apply Infinite.of_injective e
  intro i k l
  have u : (i : Ordinal.{u}) = k := congrArg (fun x : Set.Iio (κ n) => x.val.val) l
  exact_mod_cast u

theorem index_interval (L : Leveled) (i : ℕ) : ∃ n,
    kappa (initial L) (root L) n ≤ i ∧ i < kappa (initial L) (root L) (n+1) := by
  have t := width_spec L i
  cases e : width L i with
  | zero =>
    rw [e,Full.at_zero] at t
    exact (Nat.not_lt_zero _ t).elim
  | succ n =>
    refine ⟨n,le_of_not_gt (fun u => ?_),e ▸ t⟩
    exact (Nat.not_succ_le_self n) (e.symm.trans_le (width_le u))

theorem anchor_size (h : validAt) (t : i < orbitAt (n+1)) :
    #(Set.Iio (anchorHeight z h i)) ≤ #(Set.Iio (κ n)) := by
  letI := many_below z n
  rw [anchor_near z h t]
  apply (height_scale z h (n+1)).cap (ho:=ho) (prefix_fits z t)
  intro a l
  obtain ⟨k,b,rfl⟩ := Limit.prior_iff.mp l
  exact (kappa_strictMono A z).monotone (Nat.lt_succ_iff.mp b)

theorem anchor_card (h : validAt) (l : orbitAt n ≤ i) (t : i < orbitAt (n+1)) :
    #(Set.Iio (anchorHeight z h i)) = #(Set.Iio (κ n)) := by
  have w : κ n ≤ anchorHeight z h i :=
    (anchor_orbit z h n).symm.trans_le ((anchor_strict z h).monotone l)
  exact (anchor_size z h t).antisymm (mk_le_mk_of_subset (Set.Iio_subset_Iio w))

theorem gamma_orbit (L : Leveled) (n : ℕ) :
    (γ) (kappa (initial L) (root L) n) = κ n := by
  rw [Full.address_nat]
  exact (Full.address L A z n).symm

theorem anchor_interior (h : validAt) (l : orbitAt n < i) (t : i < orbitAt (n+1)) :
    anchorHeight z h i < (γ) i := by
  have m : κ n < (γ) i :=
    (gamma_orbit z L n).symm.trans_lt (RealizeAbstractTables.strict A z l)
  by_contra! w
  exact below_crit_size (RealizeAbstractTables.num A z (2^i)) m
    ((mk_le_mk_of_subset (Set.Iio_subset_Iio w)).trans (anchor_size z h t))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_card
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_interior
