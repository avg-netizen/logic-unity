import RoadMixedRecogCan
set_option autoImplicit false
namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
def B : Mixed := .move .seed .seed 0 Fin.elim0 []
def X1 : Mixed := .move .seed .seed 1 (fun _ => B) [0, 1]
def Y1 : Mixed := .move .seed .seed 1 (fun _ => .move .seed .seed 2 (fun i => if i.1 = 0 then B else .seed) [0, 1, 3]) [0]
example : emitTape (epsStep 5) X1 = tp X1 := by decide +kernel
example : emitTape (epsStep 5) Y1 = tp Y1 := by decide +kernel
example : rscovB (tp X1) (tp Y1) = false := by decide +kernel
example : MixedRows.rcovB (tp X1) (tp Y1) = true := by decide +kernel
end LogicUnity.CrossRepo.MixedRecog
