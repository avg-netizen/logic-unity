import LogicUnity.CrossRepo.JointPinsWellorderWindowRigidTies

/-!
# A global projection test only at principal gaps

The map acts on the full ordinal interval. For the strictness
test it only has to distinguish one pair of cofinal sequences
modulo an ultrafilter, and only when that pair is indistinguishable
under every bounded generated projection.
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

structure PrincipalGap (p d : O) : Prop where
  gap : Gap z p d
  source : PAdd p.val
  target : PAdd d.val
  wide : κ 1 ≤ breadth p

theorem Earliest.principal_gap (h : Earliest z p d) : PrincipalGap z p d := by
  refine ⟨h.witness.1,h.value_principal z,?_,h.wide z⟩
  intro a b t u
  exact h.add_closed z (show (⟨a,t.trans d.prop⟩ : O) < d from t)
    (show (⟨b,u.trans d.prop⟩ : O) < d from u)

structure CofinalPair (x : ℕ → O) (W : Ultrafilter (ℕ × ℕ)) : Prop where
  escapes : ∀ a, {e | a < x e.1 ∧ x e.1 < x e.2} ∈ W
  same : ∀ n, {e | cap z n (x e.1) = cap z n (x e.2)} ∈ W

def GlobalTest :=
  ∀ p d, PrincipalGap z p d → ∀ x W, CofinalPair z x W →
    ∃ f, Projection z f ∧ f p < d ∧ distinguishes W (f ∘ x)

theorem global_iff : GlobalTest z ↔ Bounds.Solvable act := by
  constructor
  · intro h
    by_contra v
    obtain ⟨p,d,r⟩ := (earliest_iff z).mpr v
    obtain ⟨R,u,i,W,e,t⟩ := r.rigid z
    have m := Bounds.Problem.solves_least u
    have c : CofinalPair z (Bounds.Problem.least u) W :=
      ⟨t.escapes z r.witness.1 m e,t.equal_caps z r.witness.1 m e⟩
    obtain ⟨f,w,b,y⟩ := h _ _ (r.principal_gap z) _ _ c
    have l : (f ∘ Bounds.Problem.least u) i < d := (congrArg f e).trans_lt b
    exact (r.witness.1.bot _ l).not_ge (t.upper z m (w.restrict z _) y)
  intro h p d v x W c
  obtain ⟨f,m,w,t⟩ := global_map z h (Set.countable_range x) v.gap.top
  exact ⟨f,m,t,Filter.mem_of_superset (c.escapes p) (fun e h =>
    w (Set.mem_range_self e.1) (Set.mem_range_self e.2) h.2)⟩

theorem GlobalTest.tests (h : GlobalTest z) : Critical ∧ Tables :=
  ⟨((global_iff z).mp h).critical,((global_iff z).mp h).tables⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.principal_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.global_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.GlobalTest.tests
