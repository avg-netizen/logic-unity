import LogicUnity.CrossRepo.JointPinsWellorderWindowMergeOrder

/-!
# Relaxing strict comparisons independently

The selected comparisons stay strict. All others stay present
as nonstrict comparisons through the common tail of actions,
which fixes each prescribed ordinal eventually.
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

def relax (R : Bounds.Problem) (F : ℕ → ℕ → Prop) : Bounds.Problem where
  lt l i := R.lt l i ∧ F l i
  move k i l := R.move k i l ∨ R.lt l i

structure Paint (R : Bounds.Problem) (F : ℕ → ℕ → Prop) (x : ℕ → O) : Prop where
  ordinary : ∀ l i, R.lt l i → x l ≤ x i
  selected : ∀ l i, R.lt l i → F l i → x l < x i
  moves : ∀ k i l, R.move k i l → x l ≤ (U) (k+1) (x i)

theorem paint_iff : Paint z R F x ↔ (relax R F).Solves shifted x := by
  constructor
  · intro h
    refine ⟨fun _ _ t => h.selected _ _ t.1 t.2,?_⟩
    rintro k i l (v|v)
    · exact h.moves _ _ _ v
    exact (h.ordinary _ _ v).trans ((A).act_strictMono (D (k+1))).le_apply
  intro h
  refine ⟨?_,fun _ _ t e => h.1 _ _ ⟨t,e⟩,fun _ _ _ t => h.2 _ _ _ (.inl t)⟩
  intro l i t
  obtain ⟨k,u⟩ := orbit_cofinal z (x i)
  have w : (A).act (D (k+1)) (x i) = x i :=
    (A).crit_fix _ _ (by rw [crit_uWord]; exact u.trans (kappa_lt_succ A z k))
  exact (show x l ≤ (A).act (D (k+1)) (x i) from h.2 k i l (.inr t)).trans_eq w

theorem paint_all (m : R.Solves shifted x) (F : ℕ → ℕ → Prop) :
    Paint z R F x :=
  ⟨fun _ _ e => (m.1 _ _ e).le,fun _ _ e _ => m.1 _ _ e,m.2⟩

theorem Paint.merge (u : Paint z R F x) (v : Paint z R G y) :
    Paint z R (fun l i => F l i ∨ G l i) (fun i => Windows.merge z (x i) (y i)) := by
  refine ⟨fun _ _ e => merge_mono z (u.ordinary _ _ e) (v.ordinary _ _ e),?_,?_⟩
  · rintro l i e (w|w)
    · exact (merge_lt z (u.selected _ _ e w) _).trans_le
        (merge_mono z le_rfl (v.ordinary _ _ e))
    exact (merge_mono z (u.ordinary _ _ e) le_rfl).trans_lt
      (merge_lt_right z (v.selected _ _ e w) _)
  intro k i l e
  rw [merge_shift]
  exact merge_mono z (u.moves _ _ _ e) (v.moves _ _ _ e)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.paint_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Paint.merge
