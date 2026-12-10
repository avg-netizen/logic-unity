import LogicUnity.Lanes.AstraA.Boundary
import LogicUnity.Lanes.AstraA.Tail

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

noncomputable def limitAction (s : O) := ⨆ n : ℕ, action n s

theorem action_fixed {n k : ℕ} (h : n ≤ k) (s : O) : scale n (action (k+1) s) = action (k+1) s := by
  have H := (push_value (calibrates k) s).1.2 0 (opow_pos _ omega0_pos)
  rw [veblenWith_zero] at H
  change scale k (action (k+1) s) = action (k+1) s at H
  induction h using Nat.decreasingInduction with
  | self => exact H
  | of_succ n _ ih =>
    have pos : 0 < action (k+1) s := zero_le.trans_lt ((calibrates _).expansive _)
    have e := veblenWith_veblenWith_of_lt (calibrates n).normal pos (0 : O)
    change veblenWith (scale n) 0 (scale (n+1) _) = scale (n+1) _ at e
    rwa [veblenWith_zero, ih] at e

theorem limitAction_next (s : O) :
    IsLeast {z : O | s < z ∧ ∀ n, scale n z = z} (limitAction s) := by
  refine ⟨⟨((calibrates 0).expansive s).trans_le (Ordinal.le_iSup (fun n => action n s) 0), ?_⟩, ?_⟩
  · intro n
    apply le_antisymm _ (calibrates n).normal.strictMono.le_apply
    rw [limitAction, (calibrates n).normal.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro k
    let j := max n k
    have le := (action_strict s).monotone ((le_max_right n k).trans (Nat.le_succ j))
    exact ((calibrates n).normal.monotone le).trans ((action_fixed (le_max_left n k) s).le.trans
      (Ordinal.le_iSup (fun k => action k s) (j+1)))
  · rintro z ⟨hz,fix⟩
    apply Ordinal.iSup_le
    intro n
    exact (le_trans (by
      have H := Hier_idx_mono (calibrates n).expansive s (zero_le : (0 : O) ≤ 1)
      rwa [Hier_zero] at H) (((calibrates n).nextFixed s).2 ⟨hz,fix n⟩))

noncomputable def lambdaFamily : O → O := derivFamily scale

theorem limitAction_step (b : O) : limitAction (lambdaFamily b) = lambdaFamily (b+1) := by
  have hn := isNormal_derivFamily scale
  have range_iff := fun {z : O} => @mem_range_derivFamily _ scale _ (fun n => (calibrates n).normal) z
  apply (limitAction_next _).unique
  constructor
  · exact ⟨hn.strictMono (lt_add_one b), range_iff.1 ⟨b+1,rfl⟩⟩
  · rintro z ⟨hz,hz'⟩
    obtain ⟨a,rfl⟩ := range_iff.2 hz'
    exact hn.monotone (Order.add_one_le_of_lt (hn.strictMono.lt_iff_lt.1 hz))

theorem lambda_zero : lambdaFamily 0 = siblingOrdinal := by
  symm
  apply sibling_least.unique
  constructor
  · exact (mem_range_derivFamily (fun n => (calibrates n).normal)).1 ⟨0,rfl⟩
  · intro z hz
    obtain ⟨a,rfl⟩ := (mem_range_derivFamily (fun n => (calibrates n).normal)).2 hz
    exact (isNormal_derivFamily scale).monotone zero_le

theorem iterate_bare (k n : ℕ) :
    (extendMarker .nil)^[n] (op5 (markers k)) = action (k+n) := by
  induction n with
  | zero => exact op_markers k
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext s
    show MH (action (k+n)) (ω ^ ((0 : O) + ω ^ s)) s = MH (action (k+n)) (ω ^ ω ^ s) s
    rw [zero_add]

theorem tail_limit_action (r i : U5) (k : ℕ) :
    tailValue r i (markers k) .nil = t5 r + ω ^ ω ^ limitAction (t5 i) := by
  unfold tailValue
  simp only [iterate_bare]
  congr 3
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun j => action j (t5 i)) (k+n)
  · exact Ordinal.iSup_le fun n => ((action_strict (t5 i)).monotone (Nat.le_add_left n k)).trans
      (Ordinal.le_iSup (fun j => action (k+j) (t5 i)) n)

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.limitAction_next
#print axioms LogicUnity.Lanes.AstraA.limitAction_step
#print axioms LogicUnity.Lanes.AstraA.lambda_zero
#print axioms LogicUnity.Lanes.AstraA.tail_limit_action
