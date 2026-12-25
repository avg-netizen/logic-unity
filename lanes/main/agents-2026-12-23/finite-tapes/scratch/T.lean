import RoadWeakBaseTapStdRow
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack
#print Mixed.legal
#check @WeakBase.mem_relSet
#print axioms WeakBase.Std.RR_std
set_option pp.fullNames true in
#print Mixed.legal
open Lean in
#eval show MetaM Unit from do
  for (n, i) in (← getEnv).constants.map₁.toList do
    if (`LogicUnity).isPrefixOf n && !n.isInternal && (n.toString.splitOn "legal").length > 1 then
      if (i.type.getUsedConstants.contains ``LogicUnity.CrossRepo.BOPath.Above.Words.lower) || (i.type.getUsedConstants.contains ``LogicUnity.CrossRepo.PointerCover.Stack.Mixed.move) then logInfo m!"{n}: {i.type}"
