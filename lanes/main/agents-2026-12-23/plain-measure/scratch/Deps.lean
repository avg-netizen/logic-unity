import PlainMeas
import Lean
open Lean Elab Command
-- the constants of the namespace that a statement uses, directly or through definitions
partial def go (env : Environment) (n : Name) (s : NameSet) : NameSet :=
  if s.contains n || !(`LogicUnity).isPrefixOf n then s else
    match env.find? n with
    | none => s
    | some c =>
      let u := c.type.getUsedConstants ++ (match c.value? with | some v => v.getUsedConstants | none => #[]) ++ (match c with | .inductInfo i => i.ctors.toArray | _ => #[])
      u.foldl (fun s m => go env m s) (s.insert n)
run_cmd do
  let env ← getEnv
  for n in [`AllLevels, `OneMeasure, `OneMeasureLevel, `IteratesExist, `IteratesUnique, `IteratesWellFounded, `MapsElementary, `Comparison, `TwoOrdinals] do
    let s := go env (`LogicUnity.CrossRepo.PlainMeas ++ n) {}
    let l := s.toList.filter fun m => !m.isInternal && m.getPrefix == `LogicUnity.CrossRepo.PlainMeas || m.getPrefix == `LogicUnity.CrossRepo.PlainMeas.Str && ["Pair","Val","Fun","Large"].contains m.getString!
    logInfo m!"{n}: {l.length - 1} notions: {l.map fun m => m.getString!}"
