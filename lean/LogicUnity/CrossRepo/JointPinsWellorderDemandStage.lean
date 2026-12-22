import LogicUnity.CrossRepo.JointPinsWellorderDemandOrigin
import LogicUnity.CrossRepo.JointPinsWellorderDemandEscape

/-!
# Demand measured in critical intervals commutes with changes of starting stage
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
variable {l r : Set.Iio o} {g : Set.Iio o → Set.Iio o} {v : Self ho}
local notation "J₀" => Horizon.index (Subtype.val z)
local notation "Primary" => Strong.initial (a := z.val) z.prop

theorem shift_shift (i n : ℕ) : uWord A (D i) n = D (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [uWord,ih,Products.Abstract.jj _ (Nat.le_add_right i n)]
    rfl

theorem orbit_shifted (i n : ℕ) : kappa A (D i) n = κ (i+n) := by
  rw [← crit_uWord,shift_shift,crit_uWord]

theorem orbit_iter (i n : ℕ) : (J₀)^[i] (κ n) = κ (i+n) := by
  induction i with
  | zero => rw [Function.iterate_zero_apply,Nat.zero_add]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Nat.succ_add]
    rfl

theorem cap_iff (a : O) (i n : ℕ) :
    demand z a i ≤ κ n ↔ FromBelow (D i) (κ (i+n)) a := by
  rw [demand_iff,depth_origin,orbit_iter]

theorem shift_cap (a : O) (k i n : ℕ) :
    demand (D k) a i ≤ kappa A (D k) n ↔ demand z a (k+i) ≤ κ n := by
  rw [cap_iff,cap_iff,shift_shift,orbit_shifted,Nat.add_assoc]

theorem bounded_demand (a : O) (i : ℕ) : ∃ n, demand z a i ≤ κ n := by
  obtain ⟨n,l⟩ := orbit_cofinal z (demand z a i)
  exact ⟨n,l.le⟩

noncomputable def tier (a : O) (i : ℕ) := Nat.find (bounded_demand z a i)

theorem tier_iff : tier z a i ≤ n ↔ demand z a i ≤ κ n := by
  refine ⟨fun h => (Nat.find_spec (bounded_demand z a i)).trans
    ((kappa_strictMono A z).monotone h),fun h => Nat.find_min' (bounded_demand z a i) h⟩

theorem tier_shift (a : O) (k i : ℕ) : tier (D k) a i = tier z a (k+i) := by
  have t (n) : tier (D k) a i ≤ n ↔ tier z a (k+i) ≤ n := by
    rw [tier_iff,tier_iff,shift_cap]
  exact ((t _).mpr le_rfl).antisymm ((t _).mp le_rfl)

theorem tier_skip (a : O) (k i : ℕ) :
    tier z ((U) k a) (skipAt k i) = tier z a i := by
  have t (n) : tier z ((U) k a) (skipAt k i) ≤ n ↔ tier z a i ≤ n := by
    rw [tier_iff,tier_iff,demand_skip]
  exact ((t _).mpr le_rfl).antisymm ((t _).mp le_rfl)

#print axioms shift_shift
#print axioms orbit_shifted
#print axioms orbit_iter
#print axioms cap_iff
#print axioms shift_cap
#print axioms bounded_demand
#print axioms tier_iff
#print axioms tier_shift
#print axioms tier_skip

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
