import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.BOPathSuccessorSearch
import LogicUnity.CrossRepo.BOPathProjectionDichotomy
import LogicUnity.CrossRepo.PointerCoverParseCompare
import LogicUnity.CrossRepo.RawStablePrefixAccess

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo
open BOPath BOPath.Above.Product PointerCover.Stack BOPath.Successor
#check @HasRankRaw
#print HasRankRaw
#check @BOPath.Root.child
#check @BOPath.prefix_gap
#check @RawStablePrefixAccess.complete_prefix_reached
#check @RawStablePrefixAccess.stable_step_prefix
#check @BOPath.Root.reached
#check @DotConeDescent.rank_below_walk
#check @Gain2StrictPrefix.prefix_rank_mono
#check @Jumps.self_position
#check @Block.position
#check @Mixed.Parse.decode
#check @Mixed.cmp_spec
#check @Mixed.exactEq_iff
#check @Mixed.cmp_eq_iff
#check @BOPath.Notation.pathOf
#check @BOPath.Notation.path_number
#print Raw.Case
#check @Raw.case
#check @rank_below_call
#print Reaches
#check @factor_block
#check @core_power
#check @hasRankRaw_unique
#check @RawCallOrder.walk
#print Position
#check @BOPath.Above.Product.extend_open
#check @BOPath.Above.Product.extend_layer
