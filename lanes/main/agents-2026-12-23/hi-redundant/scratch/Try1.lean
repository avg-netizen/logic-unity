import PureEx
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
def inn2 : Pat := [nodeRow 3 4,nodeRow 4 5]
#eval (smallG 0 inn2) == some omegaNote
#eval (smallG 3 inn2) == some omegaNote
#eval (smallG 0 []) == some 0
#eval (smallG 0 [nodeRow 3 4]) == some nOne
def ov3 : Pat := [nodeRow 3 4,nodeRow 4 5,nodeRow 4 6]
#eval (smallG 3 ov3).isSome
#eval (smallG 3 ov3) == some (rpN 0 1)
def sh (t : Tr) := (t.desc.isSome, t.rows.length, t.rows.zipIdx.filterMap (fun r => if r.1.2=1 ∧ 3 ∈ r.1.1 then some r.2 else none), t.rows.reverse.take 5)
def hi0T : Tr := .row .opn sd topS (.cat (.one .eps) (.hi topS (.cat (.one topS) (.cat (.one lowS1) (.one ins1))) 0))
#eval hi0T.desc.isSome
#eval hi0T.rows == holeT.rows
def hi1T : Tr := .row .opn sd topS (.cat (.one .eps) (.hi topS (.cat (.one topS) (.cat (.one lowS1) (.cat (.one lowS1) (.one ins1)))) 1))
#eval sh hi1T
def ovT : Tr := .row .opn sd ins1 (.cat (.one .eps) (.ovr ins1 (.cat (.one ins1) (.one ins1)) ov3 3))
#eval sh ovT
def mkT : Tr := .row .opn sd ins1 (.cat (.one .eps) (.mk ins1 (.cap ins1 (.cat (.one ins1) (.one ins1))) [.c] 1))
#eval sh mkT
def puT : Tr := .row .opn sd ins1 (.cat (.one .eps) (.put ins1 sd))
#eval sh puT
#eval holeT.rows.drop 130
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
