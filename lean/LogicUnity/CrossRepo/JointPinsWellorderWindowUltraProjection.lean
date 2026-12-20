import LogicUnity.CrossRepo.JointPinsWellorderWindowUltra

/-!
# A single ultrapower comparison suffices

For a countable sequence, retain every weak upper bound
supplied by the shifted actions. Test strictness only on one
ultrafilter of ordered pairs. At the first obstruction every
projection below the ground endpoint collapses that comparison.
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

def WeakProjection (x y : ℕ → O) :=
  ∀ k i l, x l ≤ (U) (k+1) (x i) → y l ≤ (U) k (y i)

def distinguishes (W : Ultrafilter (ℕ × ℕ)) (x : ℕ → O) :=
  {e | x e.1 < x e.2} ∈ W

theorem WeakProjection.mono (u : WeakProjection z x y) (v : x l ≤ x i) : y l ≤ y i := by
  obtain ⟨k,t⟩ := orbit_cofinal z (y i)
  have a := u k i l (v.trans ((A).act_strictMono (D (k+1))).le_apply)
  exact a.trans_eq ((A).crit_fix _ _ (by rw [crit_uWord]; exact t))

theorem projection (h : Bounds.Solvable act) (x : ℕ → O) (t : x i < (j) d) :
    ∃ y, WeakProjection z x y ∧ y i < d ∧ ∀ l s, x l < x s → y l < y s := by
  let P : Bounds.Problem := ⟨fun l s => x l < x s,fun k i l => x l ≤ (U) (k+1) (x i)⟩
  have u : P.Solves shifted x := ⟨fun _ _ h => h,fun _ _ _ h => h⟩
  obtain ⟨y,m,v⟩ := h.pull_lt u (a:=d) t
  exact ⟨y,m.2,v,m.1⟩

theorem Rigid.distinguished (w : Rigid z R i p W) (m : R.Solves shifted x) :
    distinguishes W x :=
  Filter.mem_of_superset w.strict (fun _ h => m.1 _ _ h)

theorem Rigid.upper (w : Rigid z R i p W) (m : R.Solves shifted x)
    (h : WeakProjection z x y) (e : distinguishes W y) : p ≤ (j) (y i) := by
  let F := fun l s => y l < y s
  have v : (relax R F).Solves act y := by
    refine ⟨fun _ _ u => u.2,?_⟩
    rintro k a b (u|u)
    · exact h _ _ _ (m.2 _ _ _ u)
    exact (h.mono z (m.1 _ _ u).le).trans ((A).act_strictMono (D k)).le_apply
  exact w.forces _ e _ ((paint_iff z).mpr (Bounds.push A z v))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WeakProjection.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.projection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.distinguished
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.upper
