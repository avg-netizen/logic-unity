import LogicUnity.CrossRepo.RoadWeakBaseMain
import LogicUnity.CrossRepo.RoadWeakBaseKtcSen
import LogicUnity.CrossRepo.RoadWeakBaseKcnSen
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilSen
import LogicUnity.CrossRepo.RoadWeakBaseLopSen
import LogicUnity.CrossRepo.RoadWeakBaseLoeSen
import LogicUnity.CrossRepo.RoadWeakBaseFnlSen
import LogicUnity.CrossRepo.RoadWeakBaseFnfAri
import LogicUnity.CrossRepo.RoadWeakBaseKruStd
import LogicUnity.CrossRepo.RoadWeakBaseLinCod
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let gem := (← IO.FS.lines "gem.txt").foldl (fun (s : Std.HashSet String) l => s.insert l) {}
  let want : List String := ["rca_main", "cov_nt_prv", "covc_between", "nd_pa_prv", "nd_pat_prv", "nd_eps_prv", "nd_gam_prv", "nd_phi_prv", "kt_cov_prv", "kt_cod_prv", "ktl_nat", "flmArSent_nat", "flmAr_patAr_prv", "flmAr_paAr_prv", "ffmArSent_nat", "ffmAr_paAr_prv", "unbounded_not"]
  let names := env.header.moduleNames
  let modOf (c : Name) : String := match env.getModuleIdxFor? c with | some i => (match names[i.toNat]! with | .str _ s => s | _ => "") | none => ""
  let mut found : Array Name := #[]
  for m in names, d in env.header.moduleData do
    if (m.toString.splitOn "RoadWeakBase").length > 1 then
      for c in d.constNames do
        if let .str _ s := c then if want.contains s then found := found.push c
  for t in found do
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[t]
    let mut hit : Std.HashMap String Nat := {}
    while todo.size > 0 do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let m := modOf c
      if gem.contains m || m.startsWith "Gemini" then hit := hit.insert m (hit.getD m 0 + 1)
      let some i := env.checked.get.find? c | continue
      for e in i.type.getUsedConstants do unless seen.contains e do todo := todo.push e
      if let some v := i.value? (allowOpaque := true) then for e in v.getUsedConstants do unless seen.contains e do todo := todo.push e
      if let .inductInfo v := i then for e in v.ctors do unless seen.contains e do todo := todo.push e
    IO.println s!"{t}: {seen.size} constants, by Gemini: {hit.toList}"
