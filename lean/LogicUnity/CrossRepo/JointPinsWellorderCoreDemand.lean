import LogicUnity.CrossRepo.JointPinsWellorderCoreDepthRange
import LogicUnity.CrossRepo.JointPinsWellorderCoreDepthTest

/-!
# The least generating bound at each finite depth is a finite support with ordinal values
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

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

open Reindex
variable {σ : ℕ → ℕ}
variable {w : List ℕ}
variable {y : ℕ → Set.Iio o}
local notation "γ" => RealizeAbstractTables.gamma A z

open RootCover (SmallSet)
variable {X : Type} [LinearOrder X] {F G : Finset X} {c d₀ : X}
local notation "CO" => {a : Set.Iio o // Core z a}
local notation "Bag" => SmallSet CO
variable {T : SmallSet {a : Set.Iio o // Core z a}}

variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (initial L) (root L)
local notation "promote" => @Limit.grow X _ (initial L) (root L)

variable {ρ : X → Set.Iio o}
local notation "OS" => SmallSet (Set.Iio o)
variable {T₀ : SmallSet (Set.Iio o)}


theorem depth_low (t : a < c₀) (n : ℕ) (d : O) : AtDepth z d n a := by
  have e : a = (j) a := ((A).crit_fix z a t).symm
  induction n with
  | zero =>
    exact (show FromBelow z d ((j) a) from FromBelow.constant z _ _)
      |> fun h => e.symm ▸ h
  | succ n ih => exact (seed_exact z e).mono z (fun _ l => l.symm ▸ ih)

theorem depth_bound (t : a < κ n) (k : ℕ) : AtDepth z (κ (n-k)) k a := by
  induction k generalizing n a with
  | zero =>
    rw [Nat.sub_zero]
    exact ⟨a,t.le,Generates.refl z _⟩
  | succ k ih =>
    cases n with
    | zero => exact depth_low z t _ _
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact (seed_below z (a:=κ n) t).mono z (fun _ w => ih w)

theorem depth_exists (a : O) (n : ℕ) : {d | AtDepth z d n a}.Nonempty := by
  obtain ⟨m,t⟩ := orbit_cofinal z a
  exact ⟨_,depth_bound z t n⟩

noncomputable def demand (a : O) (n : ℕ) := wellFounded_lt.min _ (depth_exists z a n)

theorem demand_iff : demand z a n ≤ d ↔ AtDepth z d n a :=
  ⟨fun t => AtDepth.increase z (wellFounded_lt.min_mem _ (depth_exists z a n)) t,
    fun t => wellFounded_lt.min_le (show d ∈ {d | AtDepth z d n a} from t)⟩

theorem demand_bound (t : a < κ n) (k : ℕ) : demand z a k ≤ κ (n-k) :=
  (demand_iff z).mpr (depth_bound z t k)

theorem demand_eq_zero (a : O) (k : ℕ) :
    demand z a k = (⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : Set.Iio o) ↔ (U) k a = (U) (k+1) a := by
  rw [←depth_silent z (d:=(⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : Set.Iio o)) (kappa_pos z 0),←demand_iff]
  exact ⟨fun h => h.le,fun h => h.antisymm (show (0 : Ordinal) ≤ (demand z a k).val from bot_le)⟩

theorem demand_finite (t : a < κ n) (v : n ≤ k) : demand z a k = (⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : Set.Iio o) := by
  have l : a < κ k := t.trans_le ((kappa_strictMono A z).monotone v)
  have r := l.trans (kappa_lt_succ A z k)
  exact (demand_eq_zero z a k).mpr (((A).crit_fix _ _
    (l.trans_eq (crit_uWord _ _ _).symm)).trans
      ((A).crit_fix _ _ (r.trans_eq (crit_uWord _ _ _).symm)).symm)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.depth_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_eq_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_finite
