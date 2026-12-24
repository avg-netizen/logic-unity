import LogicUnity.CrossRepo.RoadWeakBaseBatStd
import LogicUnity.CrossRepo.RoadWeakBaseClnNat
import LogicUnity.CrossRepo.RoadWeakBaseCvbSen
import LogicUnity.CrossRepo.RoadWeakBaseFinLinStd
import LogicUnity.CrossRepo.RoadWeakBaseFnlStd
import LogicUnity.CrossRepo.RoadWeakBaseGtsStd
import LogicUnity.CrossRepo.RoadWeakBaseGtzCtl
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilStd
import LogicUnity.CrossRepo.RoadWeakBaseKcnSen
import LogicUnity.CrossRepo.RoadWeakBaseKrsMain
import LogicUnity.CrossRepo.RoadWeakBaseLopStd
import LogicUnity.CrossRepo.RoadWeakBaseMifStd
import LogicUnity.CrossRepo.RoadWeakBaseNtySen
import LogicUnity.CrossRepo.RoadWeakBaseOnlSen
import LogicUnity.CrossRepo.RoadWeakBaseOnlStd
import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseRetDep
import LogicUnity.CrossRepo.RoadWeakBaseSocKrs
import LogicUnity.CrossRepo.RoadWeakBaseSynPar
/-! Every name in names.txt: the constants of the project whose name ends with it, with statement and axioms. -/
open Lean Elab Command Meta
run_cmd do
  let env ← getEnv
  let want := (← IO.FS.lines "names.txt").filter (· != "")
  let mut cand : Std.HashMap String (Array Name) := {}
  let last (s : String) := (s.splitOn ".").getLast!
  let keys := want.foldl (fun (h : Std.HashSet String) s => h.insert (last s)) {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot == `LogicUnity then
      for c in d.constNames do
        if let .str _ s := c then if keys.contains s then cand := cand.insert s ((cand.getD s #[]).push c)
  for w in want do
    let cs := (cand.getD (last w) #[]).filter fun c => c.toString == w || c.toString.endsWith ("." ++ w)
    let cs := if cs.size > 1 then (let g := cs.filter fun c => (c.toString.splitOn "WeakBase").length > 1; if g.size > 0 then g else cs) else cs
    IO.println s!"=== {w}: {cs.size}"
    for c in cs do
      let ax ← liftCoreM (collectAxioms c)
      let f ← liftTermElabM (do let s ← PrettyPrinter.ppSignature c; pure s.fmt)
      IO.println s!"{f.pretty 200}\n  axioms: {ax.toList}"
