import FastExpo
import TreeEx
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo cutAt selfAlt nextAlt pureAlt unlayer indexTm nextTm mulPow)
def tm (s : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!"{s}: {b}"; let u ← IO.monoMsNow; IO.eprintln s!", {u-t} ms"
def mix3 : Pat := mixT.rows ++ mixT.rows ++ mixT.rows
partial def Tri.all {β : Type} : Tri β → List β
  | .lf l => l
  | .nd a b => a.all ++ b.all
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (readName)
def go (n : ℕ) : IO Unit := do
  let U := mix3.take n
  tm s!"formOK {n}" fun _ => toString (U.all formOK)
  tm s!"root {n}" fun _ => toString (rootFor epsStep (stem++U))
  tm s!"family {n}" fun _ => toString (family epsStep (rootFor epsStep (stem++U))).length
  tm s!"liftF {n}" fun _ => toString (liftF (n/6) 5).length
  tm s!"nav {n}" fun _ => toString (((endpointQ 60 (stem++U)).map fun x => x.2.length))
#eval do for n in [92,107,113] do go n
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
