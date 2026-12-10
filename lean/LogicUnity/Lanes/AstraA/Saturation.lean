import LogicUnity.Lanes.AstraA.TailRange

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

private theorem base_le_op (l : U5) (s : O) : action 0 s ≤ op5 l s := by
  induction l with
  | nil => exact le_rfl
  | unit i l hi _ => exact hi
  | child i k hi _ =>
    apply hi.trans
    have H := Hier_idx_mono (lt_op5 i) s (zero_le : 0 ≤ ω ^ t5 k)
    rwa [Hier_zero] at H
  | tr i k hi _ =>
    apply hi.trans
    have H := MH_idx_mono (lt_op5 i) s (zero_le : 0 ≤ ω ^ t5 k)
    rwa [MH_zero] at H
  | trc i k hi _ =>
    apply hi.trans
    have H := MH_idx_mono (lt_op5 i) s (zero_le : 0 ≤ ω ^ (t5 k + ω ^ s))
    rwa [MH_zero] at H

private theorem lower_iter (l k : U5) (n : ℕ) {x y : O} (hxy : x ≤ y) :
    action n x ≤ op5 (repPending k n l) y := by
  induction n generalizing x y with
  | zero =>
    exact (add_le_add hxy (opow_le_opow_right omega0_pos hxy)).trans (base_le_op l y)
  | succ n ih =>
    change MH (action n) (ω ^ ω ^ x) x ≤
      MH (op5 (repPending k n l)) (ω ^ (t5 k + ω ^ y)) y
    exact MH_compare (fun _ _ h => ih h) (lt_op5 _) (opow_le_opow_right omega0_pos
      ((opow_le_opow_right omega0_pos hxy).trans (le_add_left le_rfl))) hxy

/-- Every well-placed occurrence of the new tail constructor has the same raw rank. -/
theorem raw_tail_exact {r i l k : U5} (hr : Top5 r) (hi : Wf5 i) (hl : WfF5 l) (hk : Kids5 k) :
    HasRankRaw (tailPat r i l k) siblingOrdinal := by
  have upper : tailValue r i l k ≤ siblingOrdinal :=
    tailTerm_upper (.tail r i l k hr hi hl hk)
  have lower : siblingOrdinal ≤ ⨆ n : ℕ, ((extendMarker k)^[n] (op5 l)) (t5 i) := by
    apply Ordinal.iSup_le
    intro n
    have H := lower_iter l k n (x := 0) (y := t5 i) zero_le
    rw [op_repPending] at H
    exact H.trans (Ordinal.le_iSup _ n)
  have he : siblingOrdinal ≤ tailValue r i l k :=
    lower.trans ((right_le_opow _ one_lt_omega0).trans
      ((right_le_opow _ one_lt_omega0).trans (le_add_left le_rfl)))
  exact (le_antisymm upper he) ▸ raw_rank_tail hr hi hl hk

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.raw_tail_exact
