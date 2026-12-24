import LogicUnity.CrossRepo.RoadWeakBaseKpiNat
/-! which theorems of the Kpi modules mention the given constants directly; and modules by Gemini or Dot behind the final theorems -/
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Kpi
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut names : List (Name × ConstantInfo) := []
  for m in ["Ax","Thin","Min","Main","Cap","Ffm","Nat"] do
    let some i := env.getModuleIdx? (Name.mkStr `LogicUnity.CrossRepo ("RoadWeakBaseKpi" ++ m)) | logInfo m!"no {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      if let some c := env.find? n then names := (n, c) :: names
  logInfo m!"{names.length} constants"
  for t in [``PiCA.one, ``ext_set, ``PiCA.sigma, ``compr, ``PiCA, ``SigmaCA, ``all_sig0, ``ex_sig0, ``LogicUnity.CrossRepo.WeakBase.RCA0.bounding] do
    logInfo m!"{t}: {(names.filter fun (n,c) => c.getUsedConstantsAsSet.contains t).map fun x => x.1.getString!}"
run_cmd do
  let env ← getEnv
  let gem := ((← IO.FS.readFile "../../kruskal-above/scratch/gem-list.txt").splitOn "\n").map String.trimAscii |>.map (·.toString)
  for t in [``pi1_kt, ``pi1_cod, ``pi1_cov, ``cov_ffm_aca, ``cov_flm_aca, ``pi1_ffm, ``pi1_flm, ``kt_true, ``cod_true, ``cov_true, ``ffm_true, ``flm_true, ``Fnl.flmArSent_nat] do
    let mut seen : Std.HashSet Name := {}
    let mut st := [t]
    let mut ms : Std.HashSet Name := {}
    while !st.isEmpty do
      let n := st.head!; st := st.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some i := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[i.toNat]!
      unless m.getRoot == `LogicUnity do continue
      ms := ms.insert m
      if let some c := env.find? n then for u in c.getUsedConstantsAsSet do st := u :: st
    let bad := ms.toList.map (·.getString!) |>.filter fun s => gem.contains s || (s.splitOn "Gemini").length > 1 || (s.splitOn "Dot").length > 1
    logInfo m!"{t}: {ms.size} modules of the project, from the list or Dot/Gemini by name: {bad.length} {bad.take 4}"
