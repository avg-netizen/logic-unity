import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.BOPathSuccessorSearch
import LogicUnity.CrossRepo.BOPathProjectionDichotomy
import LogicUnity.CrossRepo.PointerCoverParseCompare
import LogicUnity.CrossRepo.RawStablePrefixAccess

namespace LogicUnity.CrossRepo.RoadCrossRoot
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above.Product PointerCover.Stack BOPath.Successor
open scoped Ordinal
#print HasRankRaw
#print Reaches
#check @rank_below_call
#check @hasRankRaw_unique
#print Raw.Case
example (Q : Pat) : Decidable (Raw.case Q = .successor) := inferInstance
#print Ranked
#check @Mixed.Parse.compare
#print Mixed.exactEq
#check @PointerCover.Stack.Mixed.grade
#check @Position.coefficient
#check @Block.positive
#check @Above.Product.level
#check @PointerCover.Stack.thin
#print Words.amount
#check @amount
#print Tail
#check @section_tail
#check @Reaches.call
end LogicUnity.CrossRepo.RoadCrossRoot
