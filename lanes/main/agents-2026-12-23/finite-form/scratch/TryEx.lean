import RoadWeakBaseFnlSen
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadFiniteProof.Reduce LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
def emp : Fin 0 → Mixed := fun i => i.elim0
#print Pat
#print epsStep
#print factorRows

#eval emitTape (epsStep 5) .seed
#eval emitTape (epsStep 5) (.raise .seed)
#eval emitTape (epsStep 5) (.raise (.raise .seed))
#eval emitTape (epsStep 5) (.move .seed .seed 0 emp [])
#eval emitTape (epsStep 5) (.move .seed .seed 0 emp [0])
#eval decide (Covers (emitTape (epsStep 5) .seed) (emitTape (epsStep 5) (.raise .seed)))
#eval decide (Covers (emitTape (epsStep 5) (.raise .seed)) (emitTape (epsStep 5) .seed))
#eval decide (Covers (emitTape (epsStep 5) .seed) (emitTape (epsStep 5) (.move .seed .seed 0 emp [])))
#eval decide (Covers (emitTape (epsStep 5) (.move .seed .seed 0 emp [])) (emitTape (epsStep 5) .seed))
