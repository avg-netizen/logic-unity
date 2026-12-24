import LogicUnity.CrossRepo.RoadWeakBaseRcmGood
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "LogicUnity.CrossRepo.RoadWeakBaseRcm".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Rcm
#print axioms emb_value
#print axioms Reg.read
#print axioms blks
#print axioms rea_good
#print axioms ptr_uq
#print axioms emb_of_map
#print axioms map_of_emb
#print axioms rcv_iff
#print axioms rcv_clash
#print axioms le_of_rcv
#print axioms rcv_antisymm
#print axioms rcv_refl
#print axioms rcv_trans
#print axioms rcv_good
#print axioms break_rcv
#print axioms no_descent_of_rcv
universe u
-- the statements, and that the set of codes is not empty
#check @rcv_clash
#check @rcv_good
example (𝔐 : Model.{u}) [RCA0 𝔐] : ∃ U : 𝔐.N, Cod U ∧ RCv U U := ⟨_, cod_seed, rcv_refl cod_seed⟩
