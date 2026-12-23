import LogicUnity.CrossRepo.RoadCrossRootIncOmega
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
def tr (P : Pat) : List (String × Pat) :=
  (List.range 400).foldl (fun (a : List (String × Pat) × Option Pat) _ => match a.2 with
    | none => a
    | some Q => match Raw.case Q with
      | .zero => (("Z",Q)::a.1,none) | .successor => (("S",Q)::a.1,some Q.dropLast)
      | .M => (("M",Q)::a.1,M Q) | .del => (("D",Q)::a.1,none) | .limit => (("L",Q)::a.1,none)) ([],some P) |>.1.reverse
def sh1 (r : Row × ℕ) : String := s!"{(r.1.drop 1).map toString |> String.intercalate " "}/{r.2}"
#eval (tr (base ++ RawTransientClosure.copies 3 mrows 1)).forM fun p => IO.println s!"{p.1} {(p.2.drop 2).map sh1}"
#eval (tr (base ++ RawTransientClosure.copies 3 mrows 2)).forM fun p => IO.println s!"{p.1} {(p.2.drop 2).map sh1}"
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
