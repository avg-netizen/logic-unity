import LogicUnity.CrossRepo.JointPinsWellorderWindowZone

/-!
# The two-color strict test

For each countable sequence one may choose any partition into
two classes. Each class has its own cutoff, bound and strict
solution on the retained intervals. This is exactly equivalent
to the original all-orders comparison condition on the rank.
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

variable {A' : Set (ℕ × ℕ)}

def TwoClass :=
  ∀ p d, PrincipalGap z p d → ∀ x, ∃ E, Handles z p d x E ∧ Handles z p d x Eᶜ

theorem full_prices (h : Bounds.Solvable act) (t : PrincipalGap z p d)
    (x : ℕ → O) (E : Edges) (n : ℕ) :
    ∃ q < d, ∃ v, Graded z p q x (zone z x n E) v := by
  obtain ⟨f,g,b,a⟩ := normal_map z h (Set.countable_range x) t.gap.top
  have m := zone_aligned z x n E
  exact ⟨_,a,_,g.graded z t a m (fun e r =>
    b (Set.mem_range_self _) (Set.mem_range_self _) (m e r).2.1)⟩

theorem two_class_iff : TwoClass z ↔ Bounds.Solvable act := by
  constructor
  · intro h
    by_contra v
    obtain ⟨p,d,r⟩ := (earliest_iff z).mpr v
    obtain ⟨R,u,i,W,e,t⟩ := r.rigid z
    have m := Bounds.Problem.solves_least u
    have g := r.principal_gap z
    obtain ⟨E,c,b⟩ := h p d g (Bounds.Problem.least u)
    rcases W.mem_or_compl_mem E with w|w
    · exact (t.fails z g m e w) c
    exact (t.fails z g m e w) b
  intro h p d t x
  exact ⟨Set.univ,⟨0,full_prices z h t x _ _⟩,⟨0,full_prices z h t x _ _⟩⟩

theorem two_any (h : TwoClass z) (t : PrincipalGap z p d)
    (x : ℕ → O) (E : Edges) : Handles z p d x E ∧ Handles z p d x Eᶜ :=
  ⟨⟨0,full_prices z ((two_class_iff z).mp h) t x _ _⟩,
    ⟨0,full_prices z ((two_class_iff z).mp h) t x _ _⟩⟩

theorem TwoClass.tests (h : TwoClass z) : Critical ∧ Tables :=
  ⟨((two_class_iff z).mp h).critical,((two_class_iff z).mp h).tables⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.full_prices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.two_class_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.two_any
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.TwoClass.tests
