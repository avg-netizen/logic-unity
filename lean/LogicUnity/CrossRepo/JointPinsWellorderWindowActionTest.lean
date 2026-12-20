import LogicUnity.CrossRepo.JointPinsWellorderWindowTailFamily

/-!
# All-orders comparison using only left application to one test family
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

def StrictActions (T : Set (Self ho)) :=
  ∀ S : Set O, S.Countable → ∃ f : O → O, (∀ a ∈ S, (j) (f a) ≤ a) ∧
    ∀ u ∈ T, ∀ a ∈ S, ∀ b ∈ S, b < (A).act ((A).app z u) a → f b < (A).act u (f a)

theorem tail_family_iff (t : UnboundedShift τ) (s : StrictMono τ) :
    StrictActions z (tailFamily z τ) ↔ Bounds.Solvable act := by
  rw [←same_tail_iff z t s]
  constructor
  · intro c S v
    obtain ⟨f,b,r⟩ := c S v
    refine ⟨f,b,?_⟩
    intro σ h u
    rw [lift_applied z h (t.tail u).ne,lift_action z h (t.tail u).ne]
    exact r _ ⟨σ,u,h,(t.tail u).ne,rfl⟩
  intro c S v
  obtain ⟨f,b,r⟩ := c S v
  refine ⟨f,b,?_⟩
  rintro x ⟨σ,u,h,w,rfl⟩
  rw [←lift_applied,←lift_action]
  exact r _ h u

theorem action_family : ∃ T : Set (Self ho), T.Nonempty ∧ T.Countable ∧
    (∀ x ∈ T, Lifted z x ∧ (∀ w : Code, RealizeQiSource.eval C z w ≠ x) ∧
      ∀ y, Lifted z y → ¬Reindex.Preserves z ((A).app x y)) ∧
    (StrictActions z T ↔ Bounds.Solvable act) ∧
    (StrictActions z T → Critical ∧ Tables) := by
  let τ := fun n : ℕ => n+n
  have t : UnboundedShift τ := fun m => ⟨m+1,fun i h => Nat.add_lt_add_left h i⟩
  have s : StrictMono τ := fun _ _ l => Nat.add_lt_add l l
  have e := tail_family_iff z t s
  refine ⟨tailFamily z τ,⟨_,τ,⟨0,fun _ _ => rfl⟩,s,t.ne,rfl⟩,family_countable z _,?_,e,?_⟩
  · exact fun _ v => ⟨family_lifted z v,family_excluded z t v⟩
  exact fun h => ⟨(e.mp h).critical,(e.mp h).tables⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tail_family_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.action_family
