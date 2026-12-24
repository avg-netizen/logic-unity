import LogicUnity.CrossRepo.RoadWeakBaseClosTrue
open Lean in
run_meta do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadWeakBaseClosSeq, `LogicUnity.CrossRepo.RoadWeakBaseClosRec, `LogicUnity.CrossRepo.RoadWeakBaseClosFirst, `LogicUnity.CrossRepo.RoadWeakBaseClosName, `LogicUnity.CrossRepo.RoadWeakBaseClosCopy, `LogicUnity.CrossRepo.RoadWeakBaseClosRen, `LogicUnity.CrossRepo.RoadWeakBaseClosLeast, `LogicUnity.CrossRepo.RoadWeakBaseClosMain, `LogicUnity.CrossRepo.RoadWeakBaseClosStd, `LogicUnity.CrossRepo.RoadWeakBaseClosTrue]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in (env.header.moduleData[i.toNat]!).constNames do
      let ax ← Lean.collectAxioms c
      n := n + 1
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do logError m!"{c}: {a}"
  logInfo m!"{n} declarations; an error is shown for any other axiom than propext, Classical.choice, Quot.sound"
set_option pp.funBinderTypes true
open LogicUnity.CrossRepo.WeakBase
#check @crt
#check @exists_seq
#check @rec_ex
#check @rec_fun
#check @ca_iff_ranges
#check @first_tuple
#check @ca_iff_first
#check @names_lin
#check @copy_ren
#check @ren_copy
#check @ren_le
#check @least_copy
#check @LeastCop.unique
#check @ca_iff_clos
#check @Std.Cod.dom_iff
#check @Std.Cod.order
#check @Std.cop_true
#check @Std.copN_true
#check @Std.pat_true
#check @Std.cod_nat
#print SigmaCA
#print ClosFun
#print LeastCop
#print Cop
#print Same
#print Pat
#print Closed
#print Lin
#print WO
#print Std.Cod
#print Std.Tp
#print Std.Nc
