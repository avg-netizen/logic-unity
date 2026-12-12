import LogicUnity.Lanes.AstraC4.SinkPaddedBitModel
import LogicUnity.Lanes.AstraC4.SinkPaddedRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! The 599 weighted routes balance quadratic binary masks separately for
 each trit and tail, and cubic masks jointly across all tails of each trit. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkPaddedRoutes

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def code : SinkPadKey → ℕ
  | .bias c m => 32 * (c.headD 0).val + bitNumber m
  | .term c s m => 96 + 32 * (16 * (c.headD 0).val + 2^s.length + bitNumber s) + bitNumber m

/-- Reduce each existing chunk to explicit data before checking its equality.
The reducer only produces data; the following kernel proofs certify every chunk. -/
private meta def reducePadChunk (t : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit := do
  let e ← Lean.Elab.Term.elabTermAndSynthesize t none
  let e ← Lean.instantiateMVars e
  Lean.Elab.Tactic.closeMainGoalUsing `reducePadChunk fun _ _ => Lean.Meta.reduce e

private def packedChunk (data : List PadEdge) :
    List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) :=
  (SparsePadBalance.pack code (SparsePadBalance.rowsOf (sinkPadTerms 5 2) data PadEdge.src),
   SparsePadBalance.pack code (SparsePadBalance.rowsOf (sinkPadTerms 5 2) data PadEdge.dst))

private def packed0 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[0]!))

private theorem packed0_eq : packedChunk chunks[0]! = packed0 := by decide +kernel

private def packed1 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[1]!))

private theorem packed1_eq : packedChunk chunks[1]! = packed1 := by decide +kernel

private def packed2 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[2]!))

private theorem packed2_eq : packedChunk chunks[2]! = packed2 := by decide +kernel

private def packed3 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[3]!))

private theorem packed3_eq : packedChunk chunks[3]! = packed3 := by decide +kernel

private def packed4 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[4]!))

private theorem packed4_eq : packedChunk chunks[4]! = packed4 := by decide +kernel

private def packed5 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[5]!))

private theorem packed5_eq : packedChunk chunks[5]! = packed5 := by decide +kernel

private def packed6 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[6]!))

private theorem packed6_eq : packedChunk chunks[6]! = packed6 := by decide +kernel

private def packed7 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[7]!))

private theorem packed7_eq : packedChunk chunks[7]! = packed7 := by decide +kernel

private def packed8 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[8]!))

private theorem packed8_eq : packedChunk chunks[8]! = packed8 := by decide +kernel

private def packed9 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[9]!))

private theorem packed9_eq : packedChunk chunks[9]! = packed9 := by decide +kernel

private def packed10 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[10]!))

private theorem packed10_eq : packedChunk chunks[10]! = packed10 := by decide +kernel

private def packed11 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[11]!))

private theorem packed11_eq : packedChunk chunks[11]! = packed11 := by decide +kernel

private def packed12 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[12]!))

private theorem packed12_eq : packedChunk chunks[12]! = packed12 := by decide +kernel

private def packed13 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[13]!))

private theorem packed13_eq : packedChunk chunks[13]! = packed13 := by decide +kernel

private def packed14 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[14]!))

private theorem packed14_eq : packedChunk chunks[14]! = packed14 := by decide +kernel

private def packed15 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[15]!))

private theorem packed15_eq : packedChunk chunks[15]! = packed15 := by decide +kernel

private def packed16 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[16]!))

private theorem packed16_eq : packedChunk chunks[16]! = packed16 := by decide +kernel

private def packed17 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[17]!))

private theorem packed17_eq : packedChunk chunks[17]! = packed17 := by decide +kernel

private def packed18 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[18]!))

private theorem packed18_eq : packedChunk chunks[18]! = packed18 := by decide +kernel

private def packed19 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[19]!))

private theorem packed19_eq : packedChunk chunks[19]! = packed19 := by decide +kernel

private def packed20 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[20]!))

private theorem packed20_eq : packedChunk chunks[20]! = packed20 := by decide +kernel

private def packed21 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[21]!))

private theorem packed21_eq : packedChunk chunks[21]! = packed21 := by decide +kernel

private def packed22 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[22]!))

private theorem packed22_eq : packedChunk chunks[22]! = packed22 := by decide +kernel

private def packed23 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[23]!))

private theorem packed23_eq : packedChunk chunks[23]! = packed23 := by decide +kernel

private def packed24 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[24]!))

private theorem packed24_eq : packedChunk chunks[24]! = packed24 := by decide +kernel

private def packed25 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[25]!))

private theorem packed25_eq : packedChunk chunks[25]! = packed25 := by decide +kernel

private def packed26 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[26]!))

private theorem packed26_eq : packedChunk chunks[26]! = packed26 := by decide +kernel

private def packed27 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[27]!))

private theorem packed27_eq : packedChunk chunks[27]! = packed27 := by decide +kernel

private def packed28 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[28]!))

private theorem packed28_eq : packedChunk chunks[28]! = packed28 := by decide +kernel

private def packed29 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[29]!))

private theorem packed29_eq : packedChunk chunks[29]! = packed29 := by decide +kernel

private def packed30 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[30]!))

private theorem packed30_eq : packedChunk chunks[30]! = packed30 := by decide +kernel

private def packedChunks : List (List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ)) :=
  [packed0, packed1, packed2, packed3, packed4, packed5, packed6, packed7, packed8, packed9, packed10, packed11, packed12, packed13, packed14, packed15, packed16, packed17, packed18, packed19, packed20, packed21, packed22, packed23, packed24, packed25, packed26, packed27, packed28, packed29, packed30]

private theorem packedChunks_eq : chunks.map packedChunk = packedChunks := by
  change [packedChunk chunks[0]!, packedChunk chunks[1]!, packedChunk chunks[2]!, packedChunk chunks[3]!, packedChunk chunks[4]!, packedChunk chunks[5]!, packedChunk chunks[6]!, packedChunk chunks[7]!, packedChunk chunks[8]!, packedChunk chunks[9]!, packedChunk chunks[10]!, packedChunk chunks[11]!, packedChunk chunks[12]!, packedChunk chunks[13]!, packedChunk chunks[14]!, packedChunk chunks[15]!, packedChunk chunks[16]!, packedChunk chunks[17]!, packedChunk chunks[18]!, packedChunk chunks[19]!, packedChunk chunks[20]!, packedChunk chunks[21]!, packedChunk chunks[22]!, packedChunk chunks[23]!, packedChunk chunks[24]!, packedChunk chunks[25]!, packedChunk chunks[26]!, packedChunk chunks[27]!, packedChunk chunks[28]!, packedChunk chunks[29]!, packedChunk chunks[30]!] = packedChunks
  simp only [packedChunks, packed0_eq, packed1_eq, packed2_eq, packed3_eq, packed4_eq, packed5_eq, packed6_eq, packed7_eq, packed8_eq, packed9_eq, packed10_eq, packed11_eq, packed12_eq, packed13_eq, packed14_eq, packed15_eq, packed16_eq, packed17_eq, packed18_eq, packed19_eq, packed20_eq, packed21_eq, packed22_eq, packed23_eq, packed24_eq, packed25_eq, packed26_eq, packed27_eq, packed28_eq, packed29_eq, packed30_eq]

private theorem packed_same :
    SparsePadBalance.pack code (packedChunks.flatMap Prod.fst) =
    SparsePadBalance.pack code (packedChunks.flatMap Prod.snd) := by decide +kernel

private theorem same : SparsePadBalance.totals code (sinkPadTerms 5 2) chunks PadEdge.src =
    SparsePadBalance.totals code (sinkPadTerms 5 2) chunks PadEdge.dst := by
  have src : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (sinkPadTerms 5 2) data PadEdge.src)) =
      packedChunks.flatMap Prod.fst := by
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have dst : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (sinkPadTerms 5 2) data PadEdge.dst)) =
      packedChunks.flatMap Prod.snd := by
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  unfold SparsePadBalance.totals
  rw [src, dst]
  exact packed_same

/-- The left-trit layout on five binary bits excludes strict orientation
when quadratic coefficients may depend on the tail and cubic coefficients agree across tails. -/
theorem no_strict_of_sink_padded_bit_model (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 5 1 (fun _ => true) (sinkPadTerms 5 2) leftTritPadWord) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [flatten_chunks] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_padded_bit_model
