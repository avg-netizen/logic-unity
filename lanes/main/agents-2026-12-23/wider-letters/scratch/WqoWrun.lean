import WqoWex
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
namespace Wide
mutual
partial def sA : At → String
  | .sd => "C" | .ix c => s!"e({sT c})" | .mv i p q c => s!"m{i}[{sA p},{sA q};{sT c}]"
partial def sT : Tm → String
  | .z => "0" | .pw .z r => "1+" ++ sT r | .pw e r => s!"w^({sT e})+" ++ sT r | .at a r => sA a ++ "+" ++ sT r
end
def sh1 (B : Bl) : String := s!"{B.rows.length} rows, exponent {(B.ex).map sT}"
#eval toString [(seedB).rows.length,(newB 0).rows.length,(newB 1).rows.length,(wA (.ix lowT)).rows.length]
#eval (wA (.ix lowT)).rows
#eval (e0B.ex.map sT,(wA (.ix lowT)).ex.map sT)
#eval seedB.ex.map sT
#eval (newB 0).ex.map sT
#eval (newB 1).ex.map sT
def tst : List At := [.ix (.at .sd (.pw .z .z)),.ix (.pw (.at .sd (.pw .z .z)) .z),.mv 0 .sd .sd omT,.mv 1 .sd .sd (.pw (.at .sd .z) .z)]
#eval tst.map fun a => (sA a,attA a,(wA a).rows.length)
#eval tst.map fun a => decide ((wA a).ex = some (.at a .z))

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
