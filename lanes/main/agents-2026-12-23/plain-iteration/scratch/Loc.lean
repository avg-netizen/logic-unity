import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreProof
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in [`RL,`kp,`cst,`cl,`pt,`cl_eq,`exists_cl,`los_bd,`sfun_of,`sfun_co,`sfun_cst,`sfun_bounded,`graph_fun,`rl_of,`rl_sect,`mem_dfil,`SFun.re,`SFun.into,`RL.sec,`dm,`lg_const] do
    let mut r := #[]
    for p in [`LogicUnity.CrossRepo.MainCoitPart, `LogicUnity.CrossRepo.MainCoitPart.Dir, `LogicUnity.CrossRepo.MainCoitPart.Rel] do
      if env.contains (p ++ n) then r := r.push p
    logInfo m!"{n}: {r}"
