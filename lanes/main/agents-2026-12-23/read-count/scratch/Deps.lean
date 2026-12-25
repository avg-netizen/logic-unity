import LogicUnity.CrossRepo.RoadCoreTwoPlainCount
import LogicUnity.CrossRepo.RoadFreeExtMain
open Lean Elab Command Meta

/-- names that stand for a principle to be counted -/
def watch : List Name := [``Classical.choose, ``Classical.choice, ``Exists.choose, ``Classical.epsilon,
  ``Classical.propDecidable, ``Classical.byContradiction, ``Classical.skolem, ``Classical.axiomOfChoice,
  ``WellFounded.fix, ``WellFounded.induction, ``WellFounded.min, ``WellFoundedLT.induction, ``WellFounded.has_min,
  ``Nat.rec, ``Nat.find, ``Nat.strong_induction_on, ``Nat.strongRecOn, ``Nat.le_induction, ``List.rec, ``Finset.induction_on, ``Finset.induction,
  ``sSup, ``iSup, ``sInf, ``Ordinal.type, ``Ordinal.typein, ``equivShrink, ``Function.invFunOn,
  ``Ordinal, ``Order.succ, ``Set.Countable, ``Set.WellFoundedOn, ``Ordinal.bddAbove_of_small, ``Function.update, ``Encodable.decode, ``Set.Countable.exists_eq_range]

def direct (c : ConstantInfo) : NameSet :=
  let s := c.type.getUsedConstantsAsSet
  match c.value? (allowOpaque := true) with
  | some v => v.getUsedConstants.foldl (fun s n => s.insert n) s
  | none => s

partial def clos (env : Environment) (keep : Name → Bool) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: t => if seen.contains n || !keep n then clos env keep t seen else
    match env.find? n with
    | none => clos env keep t seen
    | some c => clos env keep ((direct c).toList ++ t) (seen.insert n)

/-- ours: declared in a module LogicUnity.* -/
def ours (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => (`LogicUnity).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

def report (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let s := clos env (ours env) [root] {}
  -- the auxiliary names are folded into their parent
  let mut out := s!"ROOT {root}\n"
  for n in s.toList do
    let some c := env.find? n | continue
    let m := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let k := match c with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | _ => "oth"
    let d := direct c
    let w := watch.filter d.contains
    out := out ++ s!"{k}\t{(m.getD .anonymous).componentsRev.head!}\t{n}\t{w}\n"
  logInfo out
run_cmd report ``LogicUnity.CrossRepo.RoadFree.ck_wf
run_cmd report ``LogicUnity.CrossRepo.RoadFree.exists_chn
run_cmd report ``LogicUnity.CrossRepo.RoadFree.Chn.rea
run_cmd report ``LogicUnity.CoreTwo.steps_wf
run_cmd report ``LogicUnity.CoreTwo.cov_into
