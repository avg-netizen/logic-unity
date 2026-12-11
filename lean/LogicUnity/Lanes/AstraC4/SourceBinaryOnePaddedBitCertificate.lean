import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes1
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes2
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes3
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes4
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! Weighted marked derivations whose endpoints have six free prefix bits, a
fixed binary one, and up to five binary tail bits. The certificate cancels the
offsets anchored at the empty tail and all fitted bit masks of degree at most two.
The data comes from X0009's `x0009-exact-t-6-5-full-2.json`
(SHA-256 `dcd0297e42f31123551a81aa911ba3f84d281328a2e72988b815cb5222416e60`). -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes

set_option maxRecDepth 100000

private def code : PadBitKey → ℕ
  | .offset p _ => bitNumber p
  | .term _ s m => 64 * (2^s.length + bitNumber s - 1) + bitNumber m

private def chunks : List (List PadEdge) := [[e0]] ++ chunks1 ++ chunks2 ++ chunks3 ++ chunks4

private def rest : List PadEdge := (chunks1 ++ chunks2 ++ chunks3 ++ chunks4).flatten

private theorem valid : (e0 :: rest).all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    valid0, valid1, valid2, valid3, valid4]

private theorem shape : (e0 :: rest).all (goodShape 6 0) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    shape0, shape1, shape2, shape3, shape4]

/-- Reduce each existing chunk to explicit data before checking its equality.
The reducer only produces data; the following kernel proofs certify every chunk. -/
private meta def reducePadChunk (t : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit := do
  let e ← Lean.Elab.Term.elabTermAndSynthesize t none
  let e ← Lean.instantiateMVars e
  Lean.Elab.Tactic.closeMainGoalUsing `reducePadChunk fun _ _ => Lean.Meta.reduce e

private def packedChunk (data : List PadEdge) :
    List (PadBitKey × ℕ) × List (PadBitKey × ℕ) :=
  (SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) data PadEdge.src),
   SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) data PadEdge.dst))

set_option maxHeartbeats 50000000

private def packed0 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[0]!))

private theorem packed0_eq : packedChunk chunks[0]! = packed0 := by decide +kernel

private def packed1 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[1]!))

private theorem packed1_eq : packedChunk chunks[1]! = packed1 := by decide +kernel

private def packed2 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[2]!))

private theorem packed2_eq : packedChunk chunks[2]! = packed2 := by decide +kernel

private def packed3 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[3]!))

private theorem packed3_eq : packedChunk chunks[3]! = packed3 := by decide +kernel

private def packed4 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[4]!))

private theorem packed4_eq : packedChunk chunks[4]! = packed4 := by decide +kernel

private def packed5 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[5]!))

private theorem packed5_eq : packedChunk chunks[5]! = packed5 := by decide +kernel

private def packed6 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[6]!))

private theorem packed6_eq : packedChunk chunks[6]! = packed6 := by decide +kernel

private def packed7 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[7]!))

private theorem packed7_eq : packedChunk chunks[7]! = packed7 := by decide +kernel

private def packed8 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[8]!))

private theorem packed8_eq : packedChunk chunks[8]! = packed8 := by decide +kernel

private def packed9 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[9]!))

private theorem packed9_eq : packedChunk chunks[9]! = packed9 := by decide +kernel

private def packed10 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[10]!))

private theorem packed10_eq : packedChunk chunks[10]! = packed10 := by decide +kernel

private def packed11 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[11]!))

private theorem packed11_eq : packedChunk chunks[11]! = packed11 := by decide +kernel

private def packed12 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[12]!))

private theorem packed12_eq : packedChunk chunks[12]! = packed12 := by decide +kernel

private def packed13 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[13]!))

private theorem packed13_eq : packedChunk chunks[13]! = packed13 := by decide +kernel

private def packed14 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[14]!))

private theorem packed14_eq : packedChunk chunks[14]! = packed14 := by decide +kernel

private def packed15 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[15]!))

private theorem packed15_eq : packedChunk chunks[15]! = packed15 := by decide +kernel

private def packed16 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[16]!))

private theorem packed16_eq : packedChunk chunks[16]! = packed16 := by decide +kernel

private def packed17 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[17]!))

private theorem packed17_eq : packedChunk chunks[17]! = packed17 := by decide +kernel

private def packed18 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[18]!))

private theorem packed18_eq : packedChunk chunks[18]! = packed18 := by decide +kernel

private def packed19 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[19]!))

private theorem packed19_eq : packedChunk chunks[19]! = packed19 := by decide +kernel

private def packed20 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[20]!))

private theorem packed20_eq : packedChunk chunks[20]! = packed20 := by decide +kernel

private def packed21 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[21]!))

private theorem packed21_eq : packedChunk chunks[21]! = packed21 := by decide +kernel

private def packed22 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[22]!))

private theorem packed22_eq : packedChunk chunks[22]! = packed22 := by decide +kernel

private def packed23 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[23]!))

private theorem packed23_eq : packedChunk chunks[23]! = packed23 := by decide +kernel

private def packed24 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[24]!))

private theorem packed24_eq : packedChunk chunks[24]! = packed24 := by decide +kernel

private def packed25 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[25]!))

private theorem packed25_eq : packedChunk chunks[25]! = packed25 := by decide +kernel

private def packed26 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[26]!))

private theorem packed26_eq : packedChunk chunks[26]! = packed26 := by decide +kernel

private def packed27 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[27]!))

private theorem packed27_eq : packedChunk chunks[27]! = packed27 := by decide +kernel

private def packed28 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[28]!))

private theorem packed28_eq : packedChunk chunks[28]! = packed28 := by decide +kernel

private def packed29 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[29]!))

private theorem packed29_eq : packedChunk chunks[29]! = packed29 := by decide +kernel

private def packed30 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[30]!))

private theorem packed30_eq : packedChunk chunks[30]! = packed30 := by decide +kernel

private def packed31 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[31]!))

private theorem packed31_eq : packedChunk chunks[31]! = packed31 := by decide +kernel

private def packed32 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[32]!))

private theorem packed32_eq : packedChunk chunks[32]! = packed32 := by decide +kernel

private def packed33 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[33]!))

private theorem packed33_eq : packedChunk chunks[33]! = packed33 := by decide +kernel

private def packed34 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[34]!))

private theorem packed34_eq : packedChunk chunks[34]! = packed34 := by decide +kernel

private def packed35 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[35]!))

private theorem packed35_eq : packedChunk chunks[35]! = packed35 := by decide +kernel

private def packed36 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[36]!))

private theorem packed36_eq : packedChunk chunks[36]! = packed36 := by decide +kernel

private def packed37 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[37]!))

private theorem packed37_eq : packedChunk chunks[37]! = packed37 := by decide +kernel

private def packed38 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[38]!))

private theorem packed38_eq : packedChunk chunks[38]! = packed38 := by decide +kernel

private def packed39 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[39]!))

private theorem packed39_eq : packedChunk chunks[39]! = packed39 := by decide +kernel

private def packed40 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[40]!))

private theorem packed40_eq : packedChunk chunks[40]! = packed40 := by decide +kernel

private def packed41 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[41]!))

private theorem packed41_eq : packedChunk chunks[41]! = packed41 := by decide +kernel

private def packed42 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[42]!))

private theorem packed42_eq : packedChunk chunks[42]! = packed42 := by decide +kernel

private def packed43 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[43]!))

private theorem packed43_eq : packedChunk chunks[43]! = packed43 := by decide +kernel

private def packed44 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[44]!))

private theorem packed44_eq : packedChunk chunks[44]! = packed44 := by decide +kernel

private def packed45 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[45]!))

private theorem packed45_eq : packedChunk chunks[45]! = packed45 := by decide +kernel

private def packed46 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[46]!))

private theorem packed46_eq : packedChunk chunks[46]! = packed46 := by decide +kernel

private def packed47 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[47]!))

private theorem packed47_eq : packedChunk chunks[47]! = packed47 := by decide +kernel

private def packed48 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[48]!))

private theorem packed48_eq : packedChunk chunks[48]! = packed48 := by decide +kernel

private def packed49 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reducePadChunk (← `(packedChunk chunks[49]!))

private theorem packed49_eq : packedChunk chunks[49]! = packed49 := by decide +kernel

private def packedChunks : List (List (PadBitKey × ℕ) × List (PadBitKey × ℕ)) :=
  [packed0, packed1, packed2, packed3, packed4, packed5, packed6, packed7, packed8, packed9, packed10, packed11, packed12, packed13, packed14, packed15, packed16, packed17, packed18, packed19, packed20, packed21, packed22, packed23, packed24, packed25, packed26, packed27, packed28, packed29, packed30, packed31, packed32, packed33, packed34, packed35, packed36, packed37, packed38, packed39, packed40, packed41, packed42, packed43, packed44, packed45, packed46, packed47, packed48, packed49]

private theorem packedChunks_eq : chunks.map packedChunk = packedChunks := by
  change [packedChunk chunks[0]!, packedChunk chunks[1]!, packedChunk chunks[2]!, packedChunk chunks[3]!, packedChunk chunks[4]!, packedChunk chunks[5]!, packedChunk chunks[6]!, packedChunk chunks[7]!, packedChunk chunks[8]!, packedChunk chunks[9]!, packedChunk chunks[10]!, packedChunk chunks[11]!, packedChunk chunks[12]!, packedChunk chunks[13]!, packedChunk chunks[14]!, packedChunk chunks[15]!, packedChunk chunks[16]!, packedChunk chunks[17]!, packedChunk chunks[18]!, packedChunk chunks[19]!, packedChunk chunks[20]!, packedChunk chunks[21]!, packedChunk chunks[22]!, packedChunk chunks[23]!, packedChunk chunks[24]!, packedChunk chunks[25]!, packedChunk chunks[26]!, packedChunk chunks[27]!, packedChunk chunks[28]!, packedChunk chunks[29]!, packedChunk chunks[30]!, packedChunk chunks[31]!, packedChunk chunks[32]!, packedChunk chunks[33]!, packedChunk chunks[34]!, packedChunk chunks[35]!, packedChunk chunks[36]!, packedChunk chunks[37]!, packedChunk chunks[38]!, packedChunk chunks[39]!, packedChunk chunks[40]!, packedChunk chunks[41]!, packedChunk chunks[42]!, packedChunk chunks[43]!, packedChunk chunks[44]!, packedChunk chunks[45]!, packedChunk chunks[46]!, packedChunk chunks[47]!, packedChunk chunks[48]!, packedChunk chunks[49]!] = packedChunks
  simp only [packedChunks, packed0_eq, packed1_eq, packed2_eq, packed3_eq, packed4_eq, packed5_eq, packed6_eq, packed7_eq, packed8_eq, packed9_eq, packed10_eq, packed11_eq, packed12_eq, packed13_eq, packed14_eq, packed15_eq, packed16_eq, packed17_eq, packed18_eq, packed19_eq, packed20_eq, packed21_eq, packed22_eq, packed23_eq, packed24_eq, packed25_eq, packed26_eq, packed27_eq, packed28_eq, packed29_eq, packed30_eq, packed31_eq, packed32_eq, packed33_eq, packed34_eq, packed35_eq, packed36_eq, packed37_eq, packed38_eq, packed39_eq, packed40_eq, packed41_eq, packed42_eq, packed43_eq, packed44_eq, packed45_eq, packed46_eq, packed47_eq, packed48_eq, packed49_eq]

private theorem packed_same :
    SparsePadBalance.pack code (packedChunks.flatMap Prod.fst) =
    SparsePadBalance.pack code (packedChunks.flatMap Prod.snd) := by decide +kernel

private theorem same : SparsePadBalance.totals code (bitPadTerms 6 2) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 6 2) chunks PadEdge.dst := by
  have src : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) data PadEdge.src)) =
      packedChunks.flatMap Prod.fst := by
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have dst : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) data PadEdge.dst)) =
      packedChunks.flatMap Prod.snd := by
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  unfold SparsePadBalance.totals
  rw [src, dst]
  exact packed_same

/-- A quadratic binary-prefix model with a fixed binary-one pad on six free
prefix bits precludes strict orientation of every rule. -/
theorem no_strict_of_source_binary_one_padded_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 6 0 (fun _ => true) (bitPadTerms 6 2) fixedBinaryOnePadWord) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [show chunks.flatten = e0 :: rest by rfl] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_source_binary_one_padded_bit_model
