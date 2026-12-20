import LogicUnity.CrossRepo.JointPinsWellorderWindowStrictLift

/-!
# An exact criterion involving only the lifted comparisons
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


local notation "ceil" => upper z
local notation "back" => inverse z

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

variable {E : Set (ℕ × ℕ)} {g' : ℕ × ℕ → Set.Iio o}

variable {m r : ℕ}
local notation "I" => fun n => Set.Ico (κ (n+1)) (κ (n+2))
local notation "K" => fun n => Set.Ico (κ n) (κ (n+1))

local notation "level" => grade z

open Reindex
variable {σ τ : ℕ → ℕ}
variable {P Q : (ℕ → ℕ) → Prop}

theorem global_lifts (h : Bounds.Solvable act) (c : S.Countable) :
    ∃ f, Normalized z f ∧ StrictMonoOn f S ∧ (∀ a, (j) (f a) ≤ a) ∧
      (∀ σ, ∀ t : StrictMono σ, ∀ a, f (liftIndex z (mono_prepend t) a) ≤ liftIndex z t (f a)) ∧
      StrictLift z P S f := by
  let T := S ∪ ⋃ w : List ℕ, (product z w) '' S
  have t : T.Countable := c.union (Set.countable_iUnion (fun _ => c.image _))
  obtain ⟨f,v,m,r⟩ := simultaneous_map z h t
  refine ⟨f,v,m.mono Set.subset_union_left,r,fun _ => v.lift z,⟨fun a _ => r a,?_⟩⟩
  intro σ l _ a e b u w
  obtain ⟨s,g,_⟩ := lift_word z l a (f a)
  have e' : liftIndex z (mono_prepend l) a ∈ T :=
    .inr (Set.mem_iUnion.mpr ⟨s,a,e,g.symm⟩)
  exact (m (.inl u) e' w).trans_le (v.lift z _ _)

theorem strict_lifts_iff (d : PrefixComplete P) : StrictLifts z P ↔ Bounds.Solvable act := by
  constructor
  · intro h
    apply (strict_diagrams_iff z).mp
    intro S c u
    obtain ⟨f,v⟩ := h S c
    exact ⟨f,v.diagram z d u⟩
  intro h S c
  obtain ⟨f,_,_,_,_,v⟩ := global_lifts z (P:=P) h c
  exact ⟨f,v⟩

theorem StrictLifts.tests (h : StrictLifts z P) (d : PrefixComplete P) : Critical ∧ Tables :=
  ⟨((strict_lifts_iff z d).mp h).critical,((strict_lifts_iff z d).mp h).tables⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.global_lifts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.strict_lifts_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.StrictLifts.tests
