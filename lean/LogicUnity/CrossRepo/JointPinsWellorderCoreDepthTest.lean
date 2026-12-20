import LogicUnity.CrossRepo.JointPinsWellorderCoreScheduleDepth

/-!
# A single upper bound at every finite sampling depth characterizes both all-orders tests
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

theorem budgeted_wf (t : WeakCopy z L y) (m : StrictMono y)
    [WellFoundedLT X] [Countable X] (u : Budgeted z X y) : WellFounded labelLess := by
  obtain ⟨_,v⟩ := u
  exact admitted_test z t m v

theorem byDepth_omega (t : WeakCopy z L y) (m : StrictMono y) (v : ByDepth z y) :
    WellFounded (@Limit.Less ℕ _ (initial L) (root L)) :=
  budgeted_wf z t m ((byDepth_iff z).mp v)

theorem oneCap_test (t : WeakCopy z L y) (m : StrictMono y) (v : OneCap z y) : validAt :=
  fun X _ _ _ => budgeted_wf z t m (v.budget z X)

theorem oneCap_placement (t : Placement z L y) : OneCap z y := by
  apply (omega_one_iff z).mpr
  exact ⟨fun _ => c₁,fun i => ((t.inside i).core z).admitted z (fun _ => le_rfl)⟩

theorem oneCap_test_iff : validAt ↔ ∃ y, WeakCopy z L y ∧ StrictMono y ∧ OneCap z y := by
  constructor
  · intro h
    have s := (exact_anchor z h).place z
    exact ⟨_,⟨s.action⟩,s.strict,oneCap_placement z s⟩
  rintro ⟨_,t,u,v⟩
  exact oneCap_test z t u v

theorem omega_one_budget_iff :
    validAt ↔ ∃ y, WeakCopy z L y ∧ StrictMono y ∧ Budgeted z (ℕ ⊕ₗ Unit) y := by
  simp only [←omega_one_iff,oneCap_test_iff z]

theorem critical_oneCap :
    Critical ↔ ∃ L y, WeakCopy z L y ∧ StrictMono y ∧ OneCap z y := by
  simp only [Critical,oneCap_test_iff z]

theorem tables_oneCap :
    Tables ↔ ∃ L y, WeakCopy z L y ∧ StrictMono y ∧ OneCap z y :=
  critical_tables.symm.trans (critical_oneCap z)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.byDepth_omega
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.oneCap_test_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.omega_one_budget_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_oneCap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tables_oneCap
