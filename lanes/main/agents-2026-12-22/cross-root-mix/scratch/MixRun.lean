import MixEx
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack Mixed.Normal
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {K K' : Pat → Prop}

open Calc.Gen (GenIn fastC fastC_sound genC genC_sound genC_settles Syn Wrd GenBase)
open Calc.Gen
def tm (s : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!"{s} {b}"; let u ← IO.monoMsNow; IO.eprintln s!" {u-t} ms"
#eval IO.eprintln s!"{mixE.rows.length} {mixN.rows.length}"
#eval tm "mixF 0 E" fun _ => toString (mixF 0 mixE.rows).isSome
#eval tm "mixF 0 N" fun _ => toString (mixF 0 mixN.rows).isSome
#eval tm "mixC 60 E" fun _ => toString (mixC 60 (stem ++ mixE.rows)).isSome
#eval tm "mixC 60 N" fun _ => toString (mixC 60 (stem ++ mixN.rows)).isSome
#eval tm "fastD 20 E (old reader)" fun _ => toString (fastD 20 mixE.rows).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Joint
