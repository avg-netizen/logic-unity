import LogicUnity.CrossRepo.JointPinsRankSingleRecovery
import LogicUnity.CrossRepo.JointPinsBlockSupports
import LogicUnity.CrossRepo.JointPinsProductWords
import LogicUnity.CrossRepo.RealizeRestrictionTotal

/-!
# Finite compositions of the elementary omissions

The algebra acts on the critical sequence by ordinary omissions. On
all objects the corresponding equations come from the braid law.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

def route : List ℕ → ℕ → ℕ
  | [] => id
  | p :: xs => skipAt p ∘ route xs

theorem strict (l : List ℕ) : StrictMono (route l) := by
  induction l with
  | nil => exact strictMono_id
  | cons p l ih => exact (skipAt_mono p).comp ih

theorem route_append (l r : List ℕ) : route (l ++ r) = route l ∘ route r := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.cons_append,route,ih,route];rfl

noncomputable def onRank : List ℕ → Space o → Space o
  | [] => id
  | p :: xs => (D p).val.val ∘ onRank xs

theorem onRank_append (l r : List ℕ) : onRank z (l ++ r) = onRank z l ∘ onRank z r := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.cons_append,onRank,ih,onRank];rfl

theorem strong (l : List ℕ) : Strong (onRank z l) := by
  induction l with
  | nil => exact fun _ _ => Iff.rfl
  | cons p l ih =>
    intro I _ R h v
    exact (ih h v).trans ((D p).prop h (onRank z l ∘ v))

theorem onRank_point (l : List ℕ) (i : ℕ) :
    onRank z l (V (κ i)) = V (κ (route l i)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [onRank,Function.comp_apply,ih]
    exact (point_index (D p).val (κ (route l i))).symm.trans
      (congrArg (levels o) (orbit_shift z p (route l i)))

theorem commute (h : a ≤ b) :
    (D a).val.val ∘ (D b).val.val = (D (b+1)).val.val ∘ (D a).val.val := by
  have e := (universeLaws ho).braid (D a) (D b)
  rw [Products.Abstract.jj z h] at e
  exact congrArg (fun t : Ar => t.val.val) e

theorem below (u : ∀ j ∈ l, i ≤ j)
    {x : Space o} (v : objMem x (V (κ i))) : onRank z l x = x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [onRank,Function.comp_apply,ih (fun j t => u j (List.mem_cons_of_mem _ t))]
    apply Strong.below_obj (a:=(D p).val) (D p).prop
    change objMem x (V ((A).crit (D p)))
    rw [crit_uWord]
    exact (horizon ho).increasing ((kappa_strictMono A z).monotone
      (u _ List.mem_cons_self)) v

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.route_append
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.onRank_append
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.strong
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.onRank_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.below
