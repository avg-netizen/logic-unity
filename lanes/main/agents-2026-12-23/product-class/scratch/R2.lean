import OpsClass
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te childOf)
def cand : List Pat := [stem ++ product atomRows factorRows, stem ++ layer 1 atomRows factorRows, 
 stem ++ product (product atomRows factorRows) atomRows, stem ++ product rootZero factorRows]
#eval cand.map fun P => (P.length, P, Raw.case P == .limit, Raw.case P == .M, (leafF P).isSome, (endpointQ (tapeFuel P.length) P).isSome,(gapT (P.drop 3)).isSome,(leafP P).isSome)
#eval cand.map fun P => (askB leafK 1 P)
