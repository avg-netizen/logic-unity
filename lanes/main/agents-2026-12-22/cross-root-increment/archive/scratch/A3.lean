import LogicUnity.CrossRepo.RoadCrossRootLimitMember
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
open scoped Ordinal
#print finitePowerBlocks
#print atomRows
#check @finitePowerBlocks_rank
#check @finitePowerBlocks_place
#check @fourth_copy
#check @fixedPair_covers
#check @epsilon_index
#check @window_exists
#check @named_ready
#check @run_move
#check @Product.advance
#print Product.advance
#print capStep
#print upgrade
#print feed
#print largeRows
#print windowTape
#print emitDigits
#check @pb_reached
#check @front_of_factor
#check @index_close
#check @inner_close
#check @many_close
#check @jump_expr_close
#check @eps_expr_close
#check @epsilon_jump
#check @SegE.close
#print SegE
#print SegE.den
#check @SegE.ofNat
#eval (finitePowerBlocks 3, omegaLetter 2)
#check @Src.ofNat_code
#check @Src.code
#check @pb_zero
#check @zr_mono
#check @strong
#check @sectionAfter
#check @offset_next
#check @next_spec
#check @Covered.path
example : finitePowerBlocks 3 = omegaLetter 2 := by decide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
