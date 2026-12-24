import RoadMixedRecogCan
set_option autoImplicit false
namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
def B : Mixed := .move .seed .seed 0 Fin.elim0 []
def X1 : Mixed := .move .seed .seed 1 (fun _ => B) [0, 1]
def Y1 : Mixed := .move .seed .seed 1 (fun _ => .move .seed .seed 2 (fun i => if i.1 = 0 then B else .seed) [0, 1, 3]) [0]
#eval (decide (emitTape (epsStep 5) X1 = tp X1), decide (emitTape (epsStep 5) Y1 = tp Y1), (tp X1).length, (tp Y1).length)
#eval let a := readS (tp X1); let b := readS (tp Y1); (decide (pl a = MixedRows.read (tp X1)), decide (pl b = MixedRows.read (tp Y1)), a.length, b.length)
#eval (rscovB (tp X1) (tp Y1), MixedRows.rcovB (tp X1) (tp Y1))
end LogicUnity.CrossRepo.MixedRecog
