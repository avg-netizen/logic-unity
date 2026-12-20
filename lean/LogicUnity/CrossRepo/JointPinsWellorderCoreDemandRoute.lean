import LogicUnity.CrossRepo.JointPinsWellorderCoreDemand

/-!
# Exact reindexing of all finite sampling bounds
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


theorem demand_skip (k : ℕ) (a : O) (i : ℕ) :
    demand z ((U) k a) (skipAt k i) = demand z a i := by
  have h (d) : demand z ((U) k a) (skipAt k i) ≤ d ↔ demand z a i ≤ d := by
    rw [demand_iff,demand_iff,skipAt]
    split
    · exact depth_before z (by assumption)
    exact depth_after z (by omega)
  exact ((h _).mpr le_rfl).antisymm ((h _).mp le_rfl)

theorem demand_hole (k : ℕ) (a : O) : demand z ((U) k a) k = (⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : Set.Iio o) :=
  ((demand_iff z).mpr (depth_hole z k a (⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : Set.Iio o))).antisymm
    (show (0 : Ordinal) ≤ (demand z ((U) k a) k).val from bot_le)

theorem demand_word (w : List ℕ) (a : O) (i : ℕ) :
    demand z (ground z w a) (route w i) = demand z a i := by
  induction w with
  | nil => rfl
  | cons k w ih => rw [ground,route,Function.comp_apply,demand_skip,ih]

theorem demand_off_word (w : List ℕ) (a : O) (t : i ∉ Set.range (route w)) :
    demand z (ground z w a) i = (⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : Set.Iio o) := by
  induction w generalizing i with
  | nil => exact (t ⟨i,rfl⟩).elim
  | cons k w ih =>
    rcases lt_trichotomy i k with l|rfl|l
    · have m : skipAt k i = i := if_pos l
      rw [ground,←m,demand_skip]
      exact ih (fun ⟨x,e⟩ => t ⟨x,(congrArg (skipAt k) e).trans m⟩)
    · exact demand_hole z _ _
    have m : skipAt k (i-1) = i := by rw [skipAt,if_neg (by omega)]; omega
    rw [ground,←m,demand_skip]
    exact ih (fun ⟨x,e⟩ => t ⟨x,(congrArg (skipAt k) e).trans m⟩)

theorem demand_lift (h : StrictMono σ) (a : O) (i : ℕ) :
    demand z (liftIndex z h a) (σ i) = demand z a i := by
  obtain ⟨n,t⟩ := orbit_cofinal z a
  obtain ⟨w,r⟩ := approximate h (max n i)
  have e := lift_agree z (strict w) h (fun i l => r i (l.le.trans (le_max_left ..))) t
  rw [←e,lift_ground,←r _ (le_max_right ..),demand_word]

theorem demand_off_lift (h : StrictMono σ) (a : O) (m : i ∉ Set.range σ) :
    demand z (liftIndex z h a) i = (⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : Set.Iio o) := by
  obtain ⟨n,t⟩ := orbit_cofinal z a
  obtain ⟨w,r⟩ := approximate h (max n i)
  have e := lift_agree z (strict w) h (fun i l => r i (l.le.trans (le_max_left ..))) t
  rw [←e,lift_ground]
  apply demand_off_word
  rintro ⟨x,u⟩
  have l : x ≤ i := (strict w).le_apply.trans_eq u
  exact m ⟨x,(r x (l.trans (le_max_right ..))).symm.trans u⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_skip
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_off_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.demand_off_lift
