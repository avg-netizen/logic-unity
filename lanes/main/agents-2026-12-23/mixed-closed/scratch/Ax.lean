import LogicUnity.CrossRepo.RoadMixedDseClo
import LogicUnity.CrossRepo.RoadMixedDsePts
open Lean Elab Command LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainBench.Dse
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadMixedDse").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
#check @charts_types_no
#check @charts_lies_no
#check @charts_few
#check @raise_top
#check @apart
#check @no_type
#check @valid_typesC_no
#check @closed_iff
#check @ptc_names
#check @ptc_few
#check @ptc_types_no
#check @ptc_typesC_no
#check @dia_types
#check @dia_few
#check @dia_not_least
#check @cld_few
#check @cld_typesC
#check @cld_not_lies
