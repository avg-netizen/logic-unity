import LogicUnity.Lanes.AstraA3.Embedding
import LogicUnity.Lanes.AstraA3.Domination

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators Domination

theorem iter_merge {T : Transformer} (ht : Raises T) {g h : Op} (hg : Exp g) (hh : Exp h)
    {a b : O} (hab : a ≤ b) (he : it T a g = it T a h) : it T b g = it T b h := by
  have e := Ordinal.add_sub_cancel_of_le hab
  calc it T b g = it T (b-a) (it T a g) := (iter_add ht hg a (b-a)).trans (by rw [e]) |>.symm
       _ = it T (b-a) (it T a h) := congrArg _ he
       _ = it T b h := (iter_add ht hh a (b-a)).trans (by rw [e])

theorem u5_base_le (l : U5) (s : O) : action 0 s ≤ op5 l s := by
  induction l with
  | nil => exact le_rfl
  | unit i l hi _ => exact hi
  | child i k hi _ =>
    have H := Hier_idx_mono (lt_op5 i) s (zero_le : 0 ≤ ω^t5 k)
    rw [Hier_zero] at H; exact hi.trans H
  | tr i k hi _ =>
    have H := MH_idx_mono (lt_op5 i) s (zero_le : 0 ≤ ω^t5 k)
    rw [MH_zero] at H; exact hi.trans H
  | trc i k hi _ =>
    have H := MH_idx_mono (lt_op5 i) s (zero_le : 0 ≤ ω^(t5 k+ω^s))
    rw [MH_zero] at H; exact hi.trans H

/-- Every old incoming operator has the very same omega-stage of push, at all
ordinal arguments, including arguments above Λ. -/
theorem push_omega_U5 (l : U5) : it (B 1) ω (op5 l) = limitAction := by
  funext s
  obtain ⟨n,b,hb,dom⟩ := (u5_bound l).2
  have lo : Rel 0 (action 0) (op5 l) := fun _ y h _ => (base_rel 0 h zero_le).trans (u5_base_le l y)
  have hd : Rel b (op5 l) (action n) := dom
  have low := rel_it (B_over 1) (raises_B 1) zero_le lo (lt_op5 l) ω (x := s) le_rfl zero_le
  rw [it_omega] at low
  refine le_antisymm ?_ low
  have up := rel_it (B_over 1) (raises_B 1) zero_le hd (calibrates n).expansive ω
    (le_max_left s b) (le_max_right s b)
  have shifted : it (B 1) ω (action n) = it (B 1) ω (action 0) := by
    rw [← it_finite n,iter_add (raises_B 1) (calibrates 0).expansive]
    rw [add_of_omega0_opow_le (show (n : O) < ω^(1 : O) by rw [opow_one]; exact natCast_lt_omega0 n) (by simp : ω^(1 : O) ≤ ω)]
  rw [shifted,it_omega] at up
  exact up.trans ((limitAction_next _).2 ⟨max_lt (limitAction_next s).1.1
    (hb.trans_le (sibling_least.2 (limitAction_next s).1.2)),(limitAction_next s).1.2⟩)

theorem omega_le_index (s : O) : ω ≤ ω^ω^s := by
  nth_rw 1 [← opow_one ω]
  exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))

theorem B_two_U5 (l : U5) : B 2 (op5 l) = B 2 (action 0) := by
  funext s
  exact congrFun (iter_merge (raises_B 1) (lt_op5 l) (calibrates 0).expansive (omega_le_index s)
    ((push_omega_U5 l).trans (funext it_omega).symm)) s

theorem B_absorbs_U5 (l : U5) (d : ℕ) : B (d+2) (op5 l) = B (d+2) (action 0) := by
  induction d with
  | zero => exact B_two_U5 l
  | succ d ih =>
    funext s
    apply congrFun (iter_merge (raises_B (d+2)) (lt_op5 l) (calibrates 0).expansive
      (a := 1) ((one_lt_omega0.le).trans (omega_le_index s)) _) s
    rwa [iter_one,iter_one]

/-- A two-K marker applied after a two-K marker cannot be replaced by push. -/
theorem push_reading_false (r : Roots) (i : Items) (l : Forest) :
    ¬ HasRankRaw (atUnit r i (markerSeq 2 2 l)).rows
      (r.eval.val+ω^ω^(push (B 2 l.eval.op) i.eval.val)) := by
  intro h
  have eq := hasRankRaw_unique h (raw_two_markers r i l)
  have he : Exp (B 2 l.eval.op) := fun s => (l.expansive.1 s).trans (raises_B 2 _ l.expansive.1 s)
  have lt := strict_B he i.eval.val (by decide : 1 < 2)
  exact ((add_lt_add_iff_left r.eval.val).2 ((isNormal_opow one_lt_omega0).strictMono
    ((isNormal_opow one_lt_omega0).strictMono lt))).ne eq

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.push_omega_U5
#print axioms LogicUnity.Lanes.AstraA3.B_absorbs_U5
#print axioms LogicUnity.Lanes.AstraA3.push_reading_false
