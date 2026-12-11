import LogicUnity.Lanes.AstraC4.RegularMiddleRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes

def code : RegularMiddleKey → ℕ
  | .tagged c (.offset l r) => 1024*c.val + 4*bitNumber l + bitNumber r
  | .tagged c (.tail s l r) => 1024*c.val + 32*(2^s.length + bitNumber s) +
      4*bitNumber l + bitNumber r
  | .shared s l r => 3072 + 32*(2^s.length + bitNumber s) +
      4*bitNumber l + bitNumber r

meta def reduceChunk (t : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit := do
  let e ← Lean.Elab.Term.elabTermAndSynthesize t none
  let e ← Lean.instantiateMVars e
  Lean.Elab.Tactic.closeMainGoalUsing `reduceChunk fun _ _ => Lean.Meta.reduce e

def packedChunk (d : List PadEdge) :
    List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) :=
  (SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 2) d PadEdge.src),
   SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 2) d PadEdge.dst))

def slice (b : Fin 16) (rows : List (RegularMiddleKey × ℕ)) : List (RegularMiddleKey × ℕ) :=
  SparsePadBalance.pack code (rows.filter (fun p => code p.1 % 16 == b.val))

theorem weight_slice (j : RegularMiddleKey) (rows : List (RegularMiddleKey × ℕ)) :
    keyWeight j (slice ⟨code j % 16, Nat.mod_lt _ (by decide)⟩ rows) = keyWeight j rows := by
  unfold slice
  rw [SparsePadBalance.at_pack_sorted]
  exact SparsePadBalance.keyWeight_filter_of_true j (fun k => code k % 16 == code j % 16) (by simp) rows

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
