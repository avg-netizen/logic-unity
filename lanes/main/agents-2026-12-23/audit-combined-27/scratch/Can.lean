import LogicUnity.CrossRepo.RoadMixedRecogCan
open Lean Elab Command LogicUnity.CrossRepo LogicUnity.CrossRepo.MixedRecog
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if env.header.moduleNames[i.toNat]! == `LogicUnity.CrossRepo.RoadMixedRecogCan then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
#print MixedRecog.RSCov
#print MixedRecog.IsMapS
#print MixedRows.RCov
#print MixedRows.IsMap
#print MixedRecog.pl
#check @readS_can
#check @rcov_of_rscov
#check @rcov_not_rscov
#print kX
#print kY
#eval ((tp kX).length, (tp kY).length)
#eval ((MixedRows.read (tp kX)).length, (MixedRows.read (tp kY)).length)
#eval ((readS (tp kX)).length, (readS (tp kY)).length)
example : MixedRows.rcovB (tp kX) (tp kY) = true := by decide +kernel
example : rscovB (tp kX) (tp kY) = false := by decide +kernel
-- the names of the paragraph "Covering, seen in the rows" of the Mixed page that `mixed-page-2/scratch/PageM.lean` does not print
#print axioms readS_can
#print axioms rcov_of_rscov
#print axioms rcov_not_rscov
#print axioms rs_not_less
#print axioms rscov_wqo
#print axioms rscovB_iff
open LogicUnity.CrossRepo.MixedRecog LogicUnity.CrossRepo.MixedRows in
#print axioms same_read
open LogicUnity.CrossRepo.MixedRecog LogicUnity.CrossRepo.MixedRows in
#print axioms no_relation
