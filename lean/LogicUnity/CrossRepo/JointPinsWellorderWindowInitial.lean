import LogicUnity.CrossRepo.JointPinsWellorderWindowOrigin

/-!
# The critical intervals admit ordinal arithmetic internally

Each critical point is an infinite initial ordinal. A smaller
ordinal cannot have the same cardinality since this would name
every critical label by an object of a strictly smaller rank.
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
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

open Cardinal

theorem crit_initial : IsInitial ((A).crit z).val := by
  let d := (A).crit z
  change d.val.card.ord = d.val
  apply le_antisymm (ord_card_le _)
  by_contra! t
  let a : O := ⟨d.val.card.ord,t.trans d.prop⟩
  have h : #(Set.Iio d.val) ≤ #(Set.Iio a.val) := by
    rw [Cardinal.mk_Iio_ordinal,Cardinal.mk_Iio_ordinal]
    exact (congrArg (Cardinal.lift.{u+1}) (Cardinal.card_ord d.val.card)).ge
  obtain ⟨f⟩ : Nonempty (Set.Iio d.val ↪ Set.Iio a.val) := h
  let g (i : Set.Iio d) : Set.Iio a := by
    let b := f ⟨i.val.val,i.prop⟩
    exact ⟨⟨b.val,(show b.val < a.val from b.prop).trans a.prop⟩,b.prop⟩
  have u : Function.Injective g := by
    intro i j' w
    have m : f ⟨i.val.val,i.prop⟩ = f ⟨j'.val.val,j'.prop⟩ :=
      Subtype.ext (congrArg (fun i : Set.Iio a => i.val.val) w)
    exact Subtype.ext (Subtype.ext (congrArg (fun x : Set.Iio d.val => x.val) (f.injective m)))
  let e : Set.Iio d → Cut a := fun i => ⟨_,level_lt.mpr (g i).prop⟩
  have v : Function.Injective e := by
    intro i j' h
    exact u (Subtype.ext ((levels o).injective (congrArg Subtype.val h)))
  letI : Nonempty (Set.Iio d) := crit_nonempty z
  have w : Function.Surjective (Function.invFun e) := Function.invFun_surjective v
  exact Strong.no_surjection (a:=z.val) z.prop (i:=a) t _ w

theorem kappa_initial (n : ℕ) : IsInitial (κ n).val := by
  rw [←crit_uWord]
  exact crit_initial _

theorem omega_kappa (n : ℕ) : ω < (κ n).val := by
  rw [←crit_uWord]
  exact Strong.above_omega (a:=(D n).val) (D n).prop

theorem kappa_mul (n : ℕ) : IsPrincipal (· * ·) (κ n).val :=
  (kappa_initial z n).isPrincipal_mul (omega_kappa z n).le

theorem kappa_add (n : ℕ) : IsPrincipal (· + ·) (κ n).val :=
  (kappa_initial z n).isPrincipal_add (omega_kappa z n).le


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.crit_initial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.kappa_initial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.kappa_mul
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.kappa_add
