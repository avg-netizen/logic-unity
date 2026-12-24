import LogicUnity.CrossRepo.RoadWeakBaseGtsHilSen
import LogicUnity.CrossRepo.RoadWeakBaseGtsStd
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let gem := (← IO.FS.lines "gem.txt").foldl (fun (s : Std.HashSet String) l => s.insert l) {}
  let want : List String := ["nd_s_prv", "gam_s_prv", "sSent_nat", "looseSSent_not", "s_u2_prv", "gam_u2_prv", "nd_u2_prv", "u2Sent_nat", "comp_prv", "hder_der", "hder_bot", "idn_fm", "dv_comp", "der_true", "hder_true", "not_one", "s_of_gam"]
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

#print axioms LogicUnity.CrossRepo.WeakBase.Gts.s_of_gam
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.nd_s_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.gam_s_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Std.sSent_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.tru_sSent
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.looseSSent_not
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.looseSSent_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.badS_not
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.idn_fm
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.hder_der
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.hder_bot
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.dv_comp
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.s_u2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.gam_u2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.nd_u2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.tru_u2Sent
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Std.u2Sent_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.comp_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.comp_not
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Std.der_true
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Std.hder_true
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Std.not_one
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Std.th_cax
