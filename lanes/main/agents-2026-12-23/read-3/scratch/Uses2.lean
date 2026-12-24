import LogicUnity.CrossRepo.RoadCrossRootLeastFour
import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseFnlSen
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let gem := (← IO.FS.lines "gem.txt").foldl (fun (s : Std.HashSet String) l => s.insert l) {}
  let last (m : Name) : String := match m with | .str _ s => s | _ => ""
  let modOf (c : Name) : String := match env.getModuleIdxFor? c with | some i => last env.header.moduleNames[i.toNat]! | none => ""
  for t in [`LogicUnity.CrossRepo.RoadCrossRoot.LeastFour.leastEps0, `LogicUnity.CrossRepo.RoadCrossRoot.LeastFour.four_ranks, `LogicUnity.CrossRepo.RoadCrossRoot.LeastFour.tW, `LogicUnity.CrossRepo.RoadCrossRoot.LeastFour.rank_2345, `LogicUnity.CrossRepo.RoadCrossRoot.LeastFour.Tri.ranked, `LogicUnity.CrossRepo.RoadCrossRoot.LeastFour.rank_low, `LogicUnity.CrossRepo.RoadCrossRoot.Open.leastEps0_iff, `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_shorter, `LogicUnity.CrossRepo.RoadCrossRoot.Tool.wide_yes, `LogicUnity.CrossRepo.WeakBase.Fnf.Pit.flm_pi2_prv, `LogicUnity.CrossRepo.WeakBase.Fnf.Pit.pi_nat, `LogicUnity.CrossRepo.WeakBase.Uni.ktSent_nat, `LogicUnity.CrossRepo.WeakBase.Fnl.flmArSent_nat] do
    unless env.contains t do IO.println s!"{t}: not found"; continue
    let mut seen : Std.HashMap Name Name := {}
    let mut todo : Array (Name × Name) := #[(t, t)]
    let mut hit : Std.HashMap String (Array (Name × Name)) := {}
    while todo.size > 0 do
      let (c, p) := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c p
      let m := modOf c
      if gem.contains m || m.startsWith "Gemini" then hit := hit.insert m ((hit.getD m #[]).push (c, p))
      let some i := env.checked.get.find? c | continue
      for e in i.type.getUsedConstants do unless seen.contains e do todo := todo.push (e, c)
      if let some v := i.value? (allowOpaque := true) then for e in v.getUsedConstants do unless seen.contains e do todo := todo.push (e, c)
      if let .inductInfo v := i then for e in v.ctors do unless seen.contains e do todo := todo.push (e, c)
    IO.println s!"{t}: {seen.size} constants; list: {hit.toList.map fun (m, a) => (m, a.size, (a.toList.filter (fun (x : Name × Name) => !gem.contains (modOf x.2))).take 3)}"
