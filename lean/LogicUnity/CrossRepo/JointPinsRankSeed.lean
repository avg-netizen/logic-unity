import LogicUnity.CrossRepo.JointPinsRankSmall

/-!
# Evaluation at the critical level

A first-order assertion valid at each level below the critical level
holds at that level with all its parameters transported. In particular
the critical ordinal is strictly larger than omega.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "κ" => firstMove a
local notation "K" => levels o (firstMove a)

theorem Strong.at_cut (h : Strong a.val) [Finite I]
    (P : (I → Space o) → Universe o → Space o → Prop)
    (d : Form (I:= I ⊕ Unit) (J:=Unit)
      (fun x y => P (x ∘ .inl) (y ()) (x (.inr ()))))
    (v : I → Space o)
    (s : ∀ i : Set.Iio κ, P v (hierarchy o) (levels o i.val)) :
    P (a.val ∘ v) (hierarchy o) K := by
  have w : Form (I:= I ⊕ Unit) (J:=Unit)
      (fun x y => ∀ z, belongs (y ()) z → objMem z (x (.inr ())) →
        P (x ∘ .inl) (y ()) z) := by
    apply Form.allObj
    apply Form.imp (Form.hold _ _)
    apply Form.imp (Form.member _ _)
    exact d.rename (Sum.map Sum.inl id) id
  have t : ∀ z, belongs (hierarchy o) z → objMem z K → P v (hierarchy o) z := by
    intro z b m
    obtain ⟨i,rfl⟩ := in_hierarchy.mp b
    exact s ⟨i,level_lt.mp m⟩
  have l : objMem K (a.val K) := by
    change (horizon ho).inside ((horizon ho).point κ) (a.val ((horizon ho).point κ))
    rw [←point_index,(horizon ho).ordinal]
    exact first_lt a
  exact (h.form w (Sum.elim v (fun _ => K))).mp t K (in_hierarchy.mpr ⟨_,rfl⟩) l

theorem Strong.positive (h : Strong a.val) : 0 < (κ).val := by
  by_contra! t
  have emp : EmptyObj K := by
    intro z m
    exact (not_lt_of_ge (t.trans bot_le)) (rank_lt.mp m)
  have u : EmptyObj (a.val K) :=
    (h.form (Form.empty ()) (fun _ => K)).mp emp
  exact h.change (empty_unique u emp)

theorem Strong.above_omega (h : Strong a.val) : ω < (κ).val := by
  by_contra! t
  have f : ∀ i : Set.Iio κ, EmptyObj (levels o i.val) ∨
      ∃ x, objMem x (levels o i.val) ∧ PowObj x (levels o i.val) := by
    intro i
    obtain ⟨n,e⟩ := lt_omega0.mp (show i.val.val < ω from i.prop.trans_le t)
    have H : IsSuccLimit o := ⟨not_isMin_of_lt (firstMove a).prop,ho⟩
    have p : levels o i.val = label H n := congrArg (levels o) (Subtype.ext e)
    rw [p]
    cases n with
    | zero => exact .inl (empty_label H)
    | succ n => exact .inr ⟨_,(pow_label H n _).mpr fun _ p => p,pow_label H n⟩
  rcases h.at_cut (I:=Unit) (fun _ _ z => EmptyObj z ∨
      ∃ x, objMem x z ∧ PowObj x z) (by
        apply Form.disj (Form.empty _)
        apply Form.exObj
        exact Form.conj (Form.member _ _) (Form.power _ _)) (fun _ => K) f with q|⟨x,m,p⟩
  · exact q _ (level_lt.mpr (show (⟨0,h.positive.trans (κ).prop⟩ : Set.Iio o) < κ from h.positive))
  have w : PowObj (a.val x) (a.val K) :=
    (h.form (Form.power (0 : Fin 2) 1) ![x,K]).mp p
  rw [h.below_obj m] at w
  exact h.change (pow_unique w p)


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.at_cut
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.positive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.above_omega
