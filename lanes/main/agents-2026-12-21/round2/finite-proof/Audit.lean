import LogicUnity.CrossRepo.RoadFiniteProofReduce

/-! Dependency audit: for each root, the constants reachable through types and values.
`proofs := false` follows types of everything and values of definitions only (the data);
`proofs := true` also follows the values of theorems. -/

open Lean

def auditValOf (proofs : Bool) : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | .thmInfo v => if proofs then some v.value else none
  | _ => none

def depClosure (env : Environment) (proofs : Bool) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut deps := ci.type.getUsedConstants
      if let some v := auditValOf proofs ci then deps := deps ++ v.getUsedConstants
      if let .inductInfo i := ci then deps := deps ++ i.ctors.toArray
      for d in deps do
        if !seen.contains d then stack := stack.push d
  return seen

def auditOrdLike (n : Name) : Bool := (`Ordinal).isPrefixOf n || (`Cardinal).isPrefixOf n

def auditReport (root : Name) : CoreM Unit := do
  let env ← getEnv
  if (env.find? root).isNone then
    logInfo m!"{root}: NOT FOUND"
    return
  let d := depClosure env false root
  let p := depClosure env true root
  let od := d.toList.filter auditOrdLike
  let op := p.toList.filter auditOrdLike
  logInfo m!"{root}: data {d.size} consts, {od.length} Ordinal/Cardinal {od.take 3}; with proofs {p.size} consts, {op.length} Ordinal/Cardinal {op.take 3}"

#eval show CoreM Unit from do
  for r in [
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.chain,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.bad_of_descending,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.break_of_good,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.wo_of_wqo,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.std_recognized,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.cover_iff_covers,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.source_legal,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.converse,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.eps_segment,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.tape_wqo_of_struct_wqo,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.wo_of_struct_wqo,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.decode_spec,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.before_trans,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.covers_clash,
    `LogicUnity.CrossRepo.RoadFiniteProof.Reduce.forward,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.legal,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Cover,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.test,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.cmp,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.decode,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.covers,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.covers_iff,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.source_tape,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.canonical,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.standard,
    `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.before,
    `ONote.cmp, `NONote] do
    auditReport r
