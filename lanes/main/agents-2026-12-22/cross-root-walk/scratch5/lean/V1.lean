import LogicUnity.CrossRepo.RoadCrossRootWalkParse
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
/-! Bounded test of parser completeness: every word with at most `N` nodes over the step and
the index letters of the sources with codes below 4 that have a level; for each, the segment
is built with `SegE.den`, parsed with `parseE 4`, and the parsed word's segment is compared
with the input. Two steps: (seed, seed) and (move seed seed, seed). Slot 30. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
abbrev W := SegE (Option Src)
def wstr : W → String
  | .atom none => "s"
  | .atom (some x) => "x" ++ toString x.code
  | .cat a b => "(" ++ wstr a ++ wstr b ++ ")"
  | .rep a m => wstr a ++ "^" ++ toString (m+1)
  | .cap a => "cap(" ++ wstr a ++ ")"
def atoms : List W :=
  .atom none :: ((List.range 4).filterMap fun c =>
    let s := Src.ofNat c c
    if s.lv4.isSome then some (.atom (some s)) else none)
/-- words with exactly `n` nodes, given the lists for smaller sizes (index = size - 1) -/
def nextLevel (lv : Array (List W)) : List W :=
  let n := lv.size                      -- building size n+1
  let last := lv.getD (n-1) []
  let unary := last.map .cap ++ last.map (fun a => .rep a 0) ++ last.map (fun a => .rep a 1)
  let bin := (List.range (n-1)).flatMap fun i =>           -- sizes (i+1) + (n-1-i) + 1 = n+1
    (lv.getD i []).flatMap fun a => (lv.getD (n-2-i) []).map fun b => .cat a b
  unary ++ bin
def levels (N : ℕ) : Array (List W) :=
  (List.range (N-1)).foldl (fun lv _ => lv.push (nextLevel lv)) #[atoms]
def check (p q : Src) (j : ℕ) (e : W) : Bool :=
  let L := gStep p q
  let S := e.den (advAtoms L LX) j
  match parseE 4 L (S.length + 1) j S [] with
  | some e' => decide (e'.den (advAtoms L LX) j = S)
  | none => false
def runTest (p q : Src) (N : ℕ) : String :=
  let lv := levels N
  let all := lv.toList.flatten
  let bad := all.filter fun e => !(check p q 30 e)
  "sizes " ++ toString (lv.toList.map List.length) ++ " total " ++ toString all.length
    ++ " failures " ++ toString bad.length ++ " " ++ toString ((bad.take 8).map wstr)
#eval IO.println ("atoms: " ++ toString (atoms.map wstr))
#eval IO.println ("step (seed,seed), up to 4 nodes: " ++ runTest .seed .seed 4)
#eval IO.println ("step (mv seed seed,seed), up to 4 nodes: " ++ runTest (.mv .seed .seed) .seed 4)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
