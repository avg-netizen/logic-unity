import LogicUnity.CrossRepo.RealizeProductTransfer
import LogicUnity.CrossRepo.RealizeObserverIdem
import LogicUnity.CrossRepo.RealizeQiUniversality
import LogicUnity.CrossRepo.RealizeTapeFront
import LogicUnity.CrossRepo.JointPinsWellorderPieceDilator
import LogicUnity.CrossRepo.JointPinsRankQi
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in ["RealizeProductTransfer","RealizeObserverIdem","RealizeQiUniversality","RealizeTapeFront","JointPinsWellorderPieceDilator","JointPinsRankQi"] do
    let some i := env.getModuleIdx? (.mkStr `LogicUnity.CrossRepo m) | logInfo m!"{m}: not loaded"
    for n in env.header.moduleData[i.toNat]!.constNames do
      if n.isInternal then continue
      if let some c := env.find? n then
        let u := c.type.getUsedConstants
        let s := u.filter fun k => k.getString! ∈ ["Leveled","NormalMeasure","MovesObject","universeAlgebra","FTotal"]
        logInfo m!"{m} {n.getString!}: {s.toList.map Name.getString!}"
