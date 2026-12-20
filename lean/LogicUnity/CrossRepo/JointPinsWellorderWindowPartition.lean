import LogicUnity.CrossRepo.JointPinsWellorderWindowPaint

/-!
# A finite partition law at the first nonimage minimum

Among finitely many classes of strict comparisons, one class
must retain the entire lower bound at the same coordinate,
even when every other class is relaxed.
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

def Forces (R : Bounds.Problem) (i : ℕ) (p : O) (F : ℕ → ℕ → Prop) :=
  ∀ x, Paint z R F x → p ≤ x i

theorem Earliest.value_principal (h : Earliest z p d) : PAdd p.val := by
  intro a b t u
  exact h.value_add_closed z (show (⟨a,t.trans p.prop⟩ : O) < p from t)
    (show (⟨b,u.trans p.prop⟩ : O) < p from u)

theorem Forces.mono (h : Forces z R i p F) (t : ∀ l s, R.lt l s → F l s → G l s) :
    Forces z R i p G :=
  fun _ m => h _ ⟨m.ordinary,fun _ _ u v => m.selected _ _ u (t _ _ u v),m.moves⟩

theorem Forces.union (b : PAdd p.val) :
    Forces z R i p (fun l s => F l s ∨ G l s) ↔ Forces z R i p F ∨ Forces z R i p G := by
  constructor
  · intro h
    by_contra! t
    obtain ⟨x,w⟩ := not_forall.mp t.1
    obtain ⟨u,v⟩ := Classical.not_imp.mp w
    obtain ⟨y,w⟩ := not_forall.mp t.2
    obtain ⟨m,r⟩ := Classical.not_imp.mp w
    exact (merge_bound z b (lt_of_not_ge v) (lt_of_not_ge r)).not_ge (h _ (u.merge z m))
  rintro (h|h)
  · exact h.mono z (fun _ _ _ => Or.inl)
  exact h.mono z (fun _ _ _ => Or.inr)

theorem partition (t : x i = p)
    (u : ∀ y, R.Solves shifted y → x i ≤ y i) (b : PAdd p.val)
    (e : ∀ l s, R.lt l s → F l s ∨ G l s) :
    Forces z R i p F ∨ Forces z R i p G := by
  apply (Forces.union z b).mp
  intro y v
  rw [←t]
  exact u _ ⟨fun _ _ h => v.selected _ _ h (e _ _ h),v.moves⟩

theorem Forces.minimum (h : Forces z R i p F) (m : R.Solves shifted x) (t : x i = p) :
    ∃ u : (relax R F).Feasible shifted, Bounds.Problem.least u i = p := by
  let u : (relax R F).Feasible shifted := ⟨x,(paint_iff z).mp (paint_all z m _)⟩
  exact ⟨u,(Bounds.Problem.minimum u ((paint_iff z).mp (paint_all z m _)) i).trans_eq t
    |>.antisymm (h _ ((paint_iff z).mpr (Bounds.Problem.solves_least u)))⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.value_principal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Forces.union
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.partition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Forces.minimum
