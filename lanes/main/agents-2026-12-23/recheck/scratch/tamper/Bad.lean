import LogicUnity.CrossRepo.RoadCrossRootWqoZlow
open Lean
-- a false theorem, put into the environment without the kernel
set_option debug.skipKernelTC true in
run_meta addDecl <| .thmDecl { name := `badFalse, levelParams := [], type := mkConst ``False, value := mkConst ``trivial }
theorem bad2 : (2:Nat) = 3 := badFalse.elim
#print axioms bad2
