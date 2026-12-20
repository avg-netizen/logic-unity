import LogicUnity.CrossRepo.JointPinsWellorderCoreRead

/-!
# One copy of the countable action on a fixed family of levels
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


theorem exact_core (S : Set CoreOrd) (c : S.Countable) :
    ∃ f : CoreOrd → CoreOrd, StrictMonoOn f S ∧ (∀ a ∈ S, f (within z 0 a) = a) ∧
      (∀ k a, a ∈ S → f (within z (k+1) a) = within z k (f a)) := by
  let T := S ∪ ⋃ k, (within z k) '' S
  have t : T.Countable := c.union (Set.countable_iUnion (fun _ => c.image _))
  have e (k a) (u : a ∈ S) : within z k a ∈ T :=
    .inr (Set.mem_iUnion.mpr ⟨k,a,u,rfl⟩)
  obtain ⟨f,r,v,w⟩ := read_set z _ t
  exact ⟨f,r.mono Set.subset_union_left,fun _ u => v _ (.inl u) (e _ _ u),
    fun _ _ u => w _ _ (.inl u) (e _ _ u)⟩

theorem core_solvable : Bounds.Solvable (within z) := by
  intro S c
  obtain ⟨f,r,v,w⟩ := exact_core z S c
  exact ⟨f,r,fun _ u => (v _ u).le,fun _ _ u => (w _ _ u).le⟩

def CoreCopy (L : Leveled) :=
  ∃ g : ℕ → O, StrictMono g ∧ (∀ n, Core z (g n)) ∧
    ∀ i n, g (@Limit.step (initial L) (root L) i n) ≤ (U) i (g n)

theorem CoreCopy.test (h : CoreCopy z L) : @CountableTest (initial L) (root L) := by
  obtain ⟨g,m,b,t⟩ := h
  let f := fun n => (⟨_,b n⟩ : CoreOrd)
  have d : StrictMono f := fun _ _ u => m u
  exact (core_solvable z).test (OrderEmbedding.ofStrictMono _ d) t

theorem CoreCopy.tests (h : CoreCopy z L) : Critical ∧ Tables :=
  ⟨⟨L,h.test z⟩,critical_tables.mp ⟨L,h.test z⟩⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.exact_core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.core_solvable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.CoreCopy.test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.CoreCopy.tests
