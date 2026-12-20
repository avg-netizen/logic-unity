import LogicUnity.CrossRepo.JointPinsWellorderCoreBudget

/-!
# The sample at a slot satisfies every later bound simultaneously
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

def AdmitsFrom (ρ : X → O) (c : X) (a : O) := ∀ d ≥ c, Admits z ρ d a

theorem AdmitsFrom.action (t : AdmitsFrom z ρ c a) (k : ℕ) : AdmitsFrom z ρ c ((U) k a) :=
  admits_action z k (P:=fun d => c ≤ d) (fun _ h _ l => h.trans l.le) t

theorem Core.admitted (h : ∀ c, c₁ ≤ ρ c) (t : Core z a) : AdmitsAll z ρ a := by
  intro c n
  induction n generalizing c a with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨below_mono z ((t.origin z).bound z) (h c),
      (t.closed z).mono z (fun _ v _ _ => ih v _)⟩

def LocalRead (ρ : X → O) (x : X) (p q : O) (k : Option ℕ) (a b : O) :=
  (∀ d > x, Admits z ρ d a) ∧ (p < q → a < b) ∧ match k with
    | none => q = (j) p → b = p
    | some i => q = (U) (i+1) p → b = (U) i a

theorem local_read (t : Admits z ρ c p) (q : O) (k : Option ℕ) :
    Pair z p q (LocalRead z ρ c p q k) := by
  have d : Pair z p q (fun a b => p < q → a < b) := by
    by_cases e : p < q
    · exact (Pair.reverse z (pair_permits z (k:=none) e)).mono z (fun _ _ h _ => h)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ l => (e l).elim)
  apply Pair.first z _ (t.next z)
  apply Terms.pair_and z d
  cases k with
  | none =>
    by_cases e : q = (j) p
    · exact ((Terms.pair_all z p q).last z (seed_exact z e)).mono z
        (fun _ _ h _ => h.2)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ l => (e l).elim)
  | some k =>
    by_cases e : q = (U) (k+1) p
    · subst q
      exact (shift_pair z p k).mono z (fun _ _ h _ => h.symm)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ l => (e l).elim)

theorem read_all (s : S.Countable) (v : ∀ a ∈ S, Admits z ρ c a) :
    ∃ f : O → O, ∀ a ∈ S, ∀ b ∈ S, ∀ k, LocalRead z ρ c a b k (f a) (f b) := by
  classical
  rcases S.eq_empty_or_nonempty with e|e
  · exact ⟨id,by simp [e]⟩
  letI := s.to_subtype
  letI : Nonempty S := e.to_subtype
  obtain ⟨g,w⟩ := generated_sample z (fun a : S => a.val) (fun a => (v _ a.prop).bound z)
    (fun a b => LocalRead z ρ c a.val b.val) (fun a b => local_read z (v _ a.prop) _)
  let f := fun a => if u : a ∈ S then g ⟨a,u⟩ else a
  refine ⟨f,fun a t b u k => ?_⟩
  simp only [f,dif_pos t,dif_pos u]
  exact w ⟨a,t⟩ ⟨b,u⟩ k


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.AdmitsFrom.action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Core.admitted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.local_read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.read_all
