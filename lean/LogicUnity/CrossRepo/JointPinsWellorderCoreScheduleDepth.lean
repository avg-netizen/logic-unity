import LogicUnity.CrossRepo.JointPinsWellorderCoreBefore

/-!
# Separate depth bounds suffice on ω. A last slot after ω forces a uniform bound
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

theorem AtDepth.increase (r : AtDepth z d n a) (t : d ≤ e) :
    AtDepth z e n a := by
  induction n generalizing a with
  | zero => exact below_mono z r t
  | succ n ih => exact Seed.mono z r (fun _ h => ih h)

def ByDepth (y : ℕ → O) := ∀ n, ∃ d, ∀ i, AtDepth z d n (y i)
def OneCap (y : ℕ → O) := ∃ d, ∀ n i, AtDepth z d n (y i)
def Budgeted (X : Type) [LinearOrder X] (y : ℕ → O) :=
  ∃ ρ : X → O, ∀ i, AdmitsAll z ρ (y i)

theorem ByDepth.prefix (h : ByDepth z y) (n : ℕ) :
    ∃ d, ∀ m ≤ n, ∀ i, AtDepth z d m (y i) := by
  induction n with
  | zero =>
    obtain ⟨d,v⟩ := h 0
    exact ⟨d,fun m l => (Nat.eq_zero_of_le_zero l).symm ▸ v⟩
  | succ n ih =>
    obtain ⟨d,v⟩ := h (n+1)
    obtain ⟨e,u⟩ := ih
    refine ⟨max d e,fun m l i => ?_⟩
    rcases l.eq_or_lt with rfl|t
    · exact (v i).increase z (le_max_left ..)
    exact (u _ (Nat.lt_succ_iff.mp t) i).increase z (le_max_right ..)

theorem byDepth_iff : ByDepth z y ↔ Budgeted z ℕ y := by
  constructor
  · intro h
    choose ρ t using h.prefix z
    exact ⟨ρ,fun i => (paths_iff z).mpr
      (fun c n l => t c n ((before_nat c n).mp l) _)⟩
  rintro ⟨ρ,u⟩ n
  exact ⟨ρ n,fun i => (paths_iff z).mp (u i) n n ((before_nat _ _).mpr le_rfl)⟩

theorem OneCap.budget (h : OneCap z y) (X : Type) [LinearOrder X] [Countable X] :
    Budgeted z X y := by
  obtain ⟨d,t⟩ := h
  exact ⟨fun _ => d,fun i => (paths_iff z).mpr (fun _ n _ => t n i)⟩

theorem oneCap_iff [Countable X] (t : HasInfinitePast c) :
    OneCap z y ↔ Budgeted z X y := by
  refine ⟨fun h => h.budget z X,?_⟩
  rintro ⟨ρ,h⟩
  exact ⟨ρ c,fun n i => (paths_iff z).mp (h i) c n (t.before n)⟩

theorem omega_one_iff : OneCap z y ↔ Budgeted z (ℕ ⊕ₗ Unit) y := by
  haveI : Countable (ℕ ⊕ₗ Unit) := by change Countable (ℕ ⊕ Unit); infer_instance
  exact oneCap_iff z past_omega


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.ByDepth.prefix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.byDepth_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.oneCap_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.omega_one_iff
