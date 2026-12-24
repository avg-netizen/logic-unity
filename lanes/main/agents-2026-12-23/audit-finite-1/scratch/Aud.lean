import LogicUnity.CrossRepo.RoadWeakBaseFinBound
import LogicUnity.CrossRepo.RoadWeakBaseFinCanonStd
import LogicUnity.CrossRepo.RoadWeakBaseFinChain
import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
open Lean LogicUnity.CrossRepo.WeakBase

/-! audit-finite-1: (a) definitions and statements of the modules that mention ℕ, List or Fin; (b) codes are not unique; (c) axioms. -/

def mods : List String := ["FinRec","FinTree","FinCmp","FinOrd","FinNota","FinScript","FinSource","FinCanon","FinBound","FinSum","FinCover","FinChain","TapRow","TapParse","TapLegal"]
#eval show MetaM Unit from do
  let env ← getEnv
  let mut nd : Nat := (0 : Nat); let mut nt : Nat := (0 : Nat)
  for m in mods do
    let mn := `LogicUnity.CrossRepo ++ Name.mkSimple ("RoadWeakBase" ++ m)
    let some i := env.getModuleIdx? mn | throwError "no {mn}"
    let mut d := #[]; let mut t := #[]
    for n in (env.header.moduleData[i.toNat]!).constNames do
      if n.isInternalDetail then continue
      let some c := env.find? n | continue
      let bad := [``Nat, ``List, ``Fin]
      match c with
      | .defnInfo v =>
        nd := Nat.succ nd
        let s := v.type.getUsedConstantsAsSet
        if bad.any fun b => s.contains b then d := d.push n
      | .thmInfo v =>
        nt := Nat.succ nt
        let s := v.type.getUsedConstantsAsSet
        if s.contains ``List || ((s.contains ``Nat || s.contains ``Fin) && !(s.contains ``Fn || s.contains ``OFn || s.contains ``Sig0 || s.contains ``Pi1 || s.contains ``Sig1)) then t := t.push n
      | _ => pure ()
    logInfo m!"{m}: definitions whose TYPE has ℕ, List or Fin: {d.map (·.componentsRev.head!)}\n   statements with List, or with ℕ/Fin outside Fn, Sig0: {t.map (·.componentsRev.head!)}"
  logInfo m!"definitions {nd}, theorems {nt}"

/-- Two different numbers of each model that are equivalent expressions: the code of ⟨0; seed, seed; []⟩ and the number 1, all of whose parts are 0. -/
example {𝔐 : Model.{0}} [RCA0 𝔐] : cE (cons 0 0 : 𝔐.N) (mv 0 0 0 0) = .eq ∧ (cons 0 0 : 𝔐.N) ≠ mv 0 0 0 0 := by
  have z : pd (0 : 𝔐.N) = 0 := pd_zero
  have f : fst (0 : 𝔐.N) = 0 := le_antisymm (fst_le 0) _root_.zero_le
  have s : snd (0 : 𝔐.N) = 0 := le_antisymm (snd_le 0) _root_.zero_le
  have h : hd (0 : 𝔐.N) = 0 := by rw [hd, z, f]
  have t : tl (0 : 𝔐.N) = 0 := by rw [tl, z, s]
  constructor
  · rw [cE_def]; simp [SE, mv, t1, t2, t3, h, t, cE_def, cC_def, SC, sel]
  · intro e; exact cons_ne (𝔐 := 𝔐) _ _ ((cons_inj.mp e).2).symm

#print axioms rec_size
#print axioms rec_fuel
#print axioms cmp_trans
#print axioms cE_T3
#print axioms cC_T3
#print axioms LogicUnity.CrossRepo.WeakBase.Std.can_std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.cp_std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.sh_std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.cE_std
#print axioms NT.mw_mono
#print axioms NT.lt_pw
#print axioms no_descent_codes
#print KT
#check @no_descent_codes
