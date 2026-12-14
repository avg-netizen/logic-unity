import LogicUnity.CrossRepo.DeepPairs
import LogicUnity.CrossRepo.DeepSecondValue
import LogicUnity.CrossRepo.DeepPairsExact
import LogicUnity.CrossRepo.DeepForestPointer

/-! Axiom audit for the round of A-R980 to A-R987: every theorem listed must depend only on
`propext`, `Classical.choice`, `Quot.sound`. -/
open LogicUnity.CrossRepo

#print axioms DepthLimits.supE_least_common
#print axioms DepthLimits.Tx_supE
#print axioms DeepStem.approaches_succ
#print axioms DeepStem.approaches_limit
#print axioms DeepItems.Term.Move.agree
#print axioms DeepItems.Term.Lim.converges
#print axioms DeepItems.Term.stable
#print axioms DeepItems.Pair.odd_completion
#print axioms DeepItems.Pair.four_moves
#print axioms DeepItems.Term.Move.raw
#print axioms DeepItems.Term.Lim.raw
#print axioms DeepItems.rank_append
#print axioms DeepItems.Term.rank
#print axioms DeepCalibration.deepStem_lit
#print axioms DeepCalibration.lit_E
#print axioms DeepSecondValue.twoCopies_exact
#print axioms DeepSecondValue.depth_svo_lt_gain_two
#print axioms LongDepthKicks.long_le_pointer
#print axioms DeepPairs.tape_rows
#print axioms DeepPairs.tape_rank
#print axioms DeepPairs.v_least
#print axioms DeepPairs.kicks
#print axioms DeepPairs.long_le_gain_two
#print axioms DeepPairs.long_literal
#print axioms DeepPairs.long_lt_gain_three
#print axioms DeepPairsExact.v_lt_long
#print axioms DeepPairsExact.pointer_exact
#print axioms DeepPairsExact.part_rank
#print axioms DeepPairsExact.long_lt_gain_two
#print axioms DeepForestPointer.closed_of_dominates
#print axioms DeepForestPointer.OM_lt_closed
#print axioms DeepForestPointer.closed_next
#print axioms DeepForestPointer.pointer_closed
#print axioms DeepForestPointer.leaf_read_rank
#print axioms DeepForestPointer.leaf_pointer
#check @DeepForestPointer.leaf_pointer
#check @DeepPairsExact.part_rank
#check @DeepPairsExact.long_lt_gain_two
#eval BOGainMultiplication.part 1 5
#check @DeepPairs.long_le_gain_two
#check @DeepPairs.long_literal
#check @DeepPairs.long_lt_gain_three
#check @DeepPairs.v_least
