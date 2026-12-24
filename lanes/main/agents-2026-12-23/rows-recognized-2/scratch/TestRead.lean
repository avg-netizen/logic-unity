import RoadMixedRecogRead
set_option autoImplicit false
namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
/-! test -/
def tst (p : Mixed) : Bool := decide (readS (tp p) = fs 0 (fr p))
def S : Mixed := .seed
def Z1 : Mixed := .move S S 1 (fun _ => S) [0, 1, 0, 2, 0, 1, 3, 5]
def Z2 : Mixed := .move Z1 (.raise (W 1)) 2 (fun i => if i = 0 then W 0 else .raise (W 1)) [1, 2, 0, 2, 4, 1, 3, 3, 0]
def Z3 : Mixed := .raise (.move (.raise S) S 3 (fun i => if i = 0 then S else if i = 1 then W 1 else .raise S) [2, 3, 3, 4, 0, 3, 6, 1, 7])
#eval (tst S, tst (W 0), tst (W 1), tst (W 2), tst Z1, tst Z2, tst Z3)
end LogicUnity.CrossRepo.MixedRecog
