import LogicUnity.CrossRepo.RoadCrossRootComposeRName
/-! Row counts of the tapes executed in RoadCrossRootComposeRRun and ...Compare. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial Tm
#eval (stem++factorRows : Pat).length
#eval (stem++product atomRows rootZero : Pat).length
#eval (stem++rootZero : Pat).length
#eval (inflate (stem++product rootZero rootZero) ((stem++factorRows).drop 2) : Pat).length
#eval (inflate (stem++factorRows) ((stem++product rootZero rootZero).drop 2) : Pat).length
#eval (omegaPointer ((inflate (stem++factorRows) ((stem++rootZero).drop 2)).drop 2) : Pat).length
end LogicUnity.CrossRepo.RoadCrossRoot.Compose
