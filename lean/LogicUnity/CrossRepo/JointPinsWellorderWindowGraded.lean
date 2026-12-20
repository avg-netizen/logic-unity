import LogicUnity.CrossRepo.JointPinsWellorderWindowGrade

/-!
# Strict comparisons with finitely many labels per interval pair

Assign each selected interval a point in the immediately
preceding critical interval. Constraints only point from a
lower or equal level to a higher or equal one. Their labels
are sublists of a single finite descending list.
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

def Aligned (x : ℕ → O) (E : Edges) :=
  ∀ e ∈ E, κ 1 ≤ x e.1 ∧ x e.1 < x e.2 ∧ level (x e.1) = level (x e.2)

theorem Aligned.scope (h : Aligned z x E) {e : ℕ × ℕ} (t : e ∈ E) :
    x e.1 ∈ (I) (level (x e.1)) ∧ x e.2 ∈ (I) (level (x e.1)) := by
  obtain ⟨u,v,r⟩ := h e t
  exact ⟨grade_spec z u,r.symm ▸ grade_spec z (u.trans v.le)⟩

def BundleCost (a b p q : O) (n m : ℕ) :=
  ∀ w ∈ wordList n m, b ≤ product z w a → q < ground z w p

structure Graded (p q : O) (x : ℕ → O) (E : Edges) (v : ℕ × ℕ → O) : Prop where
  floor : q ∈ (K) (level p)
  levels : ∀ e ∈ E, v e ∈ (K) (level (x e.1))
  root : ∀ e ∈ E, BundleCost z p (x e.2) q (v e) (level p) (level (x e.1))
  edge : ∀ e ∈ E, ∀ t ∈ E,
    BundleCost z (x e.1) (x t.2) (v e) (v t) (level (x e.1)) (level (x t.1))

theorem Graded.prices (v : Graded z p q x E g') (u : κ 1 ≤ p) (h : Aligned z x E) :
    Prices z p q x E g' :=
  ⟨fun _ t => (finite_needed z (grade_spec z u) (h.scope z t).2 v.floor (v.levels _ t)).mp
    (v.root _ t),
    fun _ t _ s => (finite_needed z (h.scope z t).1 (h.scope z s).2 (v.levels _ t)
      (v.levels _ s)).mp (v.edge _ t _ s)⟩

theorem PrincipalGap.ceiling (h : PrincipalGap z p d) : d ≤ κ (level p + 1) := by
  rw [←upper_eq z h.gap]
  exact upper_le z (grade_spec z (h.large z).le).2.le

theorem Normalized.graded (v : Normalized z f) (t : PrincipalGap z p d) (a : f p < d)
    (h : Aligned z x E) (s : ∀ e ∈ E, f (x e.1) < f (x e.2)) :
    Graded z p (f p) x E (fun e => f (x e.1)) := by
  have r := v.prices z p s
  exact ⟨⟨(v.slice z (grade_spec z (t.large z).le)).1,a.trans_le (t.ceiling z)⟩,
    fun _ e => ⟨(v.slice z (h.scope z e).1).1,
      (s _ e).trans_le (v.slice z (h.scope z e).2).2⟩,
    fun _ e w _ => r.root _ e w,fun _ e _ u w _ => r.edge _ e _ u w⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Graded.prices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.PrincipalGap.ceiling
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Normalized.graded
