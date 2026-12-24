import LogicUnity.CrossRepo.RoadWeakBaseLinDfn
import LogicUnity.CrossRepo.RoadWeakBaseFinCanon

/-!
# WEAK BASE: one formula for all models: lists

Members of the class `DfF` of `RoadWeakBaseLinDfn` for `app`, `nth`, `leng`, `mns` (difference) and `src` (cases for sources): each gives one formula that defines the function in every model of RCA₀.
A recursion is given by its clause, the fact that the function is a function of the model, and the fact that the clause uses the function only at smaller codes. The clause fixes the values, so it does not matter that the function is chosen
from an existence theorem.
`dfr`: the tactic `dff` with unification that unfolds no definitions; needed for functions with values <, ≡, >.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false

/-- `dff` with cheap unification: no definition is unfolded, so a rule that does not fit fails at once (except in the rules for cases, which come last, because of the decision procedures). The rules for named functions are given in the list. -/
syntax "dfr" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| dfr) => `(tactic| dfr [])
  | `(tactic| dfr [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    `(tactic| repeat' first
      | with_reducible assumption
      | with_reducible exact DfF.var _
      | with_reducible exact DfF.zero
      | with_reducible exact DfF.one
      | with_reducible exact DfO.const _
      $[| $alts:tactic]*
      | with_reducible apply DfF.vl3
      | with_reducible apply DfF.vl2
      | with_reducible apply DfF.vl
      | with_reducible apply DfF.node
      | with_reducible apply DfF.atom
      | with_reducible apply DfF.lb
      | with_reducible apply DfF.t1
      | with_reducible apply DfF.t2
      | with_reducible apply DfF.t3
      | with_reducible apply DfF.mv
      | with_reducible apply DfF.tm
      | with_reducible apply DfF.op
      | with_reducible apply DfF.xp
      | with_reducible apply DfF.ato
      | with_reducible apply DfF.cons
      | with_reducible apply DfF.hd
      | with_reducible apply DfF.tl
      | with_reducible apply DfF.pd
      | with_reducible apply DfF.pair
      | with_reducible apply DfF.add
      | with_reducible apply DfF.mul
      | with_reducible apply DfF.sel
      | with_reducible apply DfF.onum
      | with_reducible apply DfO.sel
      | with_reducible apply DfO.swap
      | with_reducible apply DfO.ofnum
      | with_reducible apply Df.eqF
      | with_reducible apply Df.neF
      | with_reducible apply Df.ltF
      | with_reducible apply Df.leF
      | with_reducible apply Df.eqO
      | with_reducible apply Df.and
      | with_reducible apply Df.or
      | with_reducible apply Df.iff
      | with_reducible apply Df.not
      | with_reducible apply Df.imp
      | with_reducible apply Df.mem
      | with_reducible apply Df.isFun
      | with_reducible apply Df.isSeq
      | with_reducible apply DfF.ent
      | with_reducible apply DfF.len
      | with_reducible apply DfF.fst
      | with_reducible apply DfF.snd
      | with_reducible apply DfF.mkS
      | with_reducible apply Df.all
      | with_reducible apply Df.ex
      | apply DfF.ite
      | apply DfO.ite)

noncomputable section
open Classical in
def dapp : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => app (v 0) (v 1) :=
  .rec2 (fun _ _ G l k => if l = 0 then k else cons (hd l) (G (tl l) k)) (by dff) (fun _ _ l _ => l) (fun _ _ => .var 0) (fun _ _ => fn_app)
    (fun _ _ l k => app_ex.choose_spec.2 l k) fun _ _ G G' l k h => by
      split_ifs with e
      · rfl
      · rw [h _ _ (tl_lt e)]
open Classical in
def dnth : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => nth (v 0) (v 1) :=
  .rec2 (fun _ _ G l i => if l = 0 then 0 else if i = 0 then hd l else G (tl l) (pd i)) (by dff) (fun _ _ l _ => l) (fun _ _ => .var 0) (fun _ _ => fn_nth)
    (fun _ _ l i => nth_ex.choose_spec.2 l i) fun _ _ G G' l i h => by
      split_ifs with e
      · rfl
      · rfl
      · rw [h _ _ (tl_lt e)]
open Classical in
def dleng : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => leng (v 0) :=
  .rec1 (fun _ _ G l => if l = 0 then 0 else G (tl l) + 1) (by dff) (fun _ _ l => l) (fun _ _ => .var 0) (fun _ _ => fn_leng)
    (fun _ _ l => leng_ex.choose_spec.2 l) fun _ _ G G' l h => by
      split_ifs with e
      · rfl
      · rw [h _ (tl_lt e)]
def dmns : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => mns (v 0) (v 1) :=
  ⟨(show Df (n := 3) (k := 0) fun 𝔐 _ w _ => (w 2 ≤ w 1 ∧ w 2 + w 0 = w 1) ∨ (w 1 < w 2 ∧ w 0 = 0) by dff).cast fun 𝔐 _ w _ => by
    change _ ↔ w 0 = mns (w 1) (w 2)
    rcases le_or_gt (w 2) (w 1) with h | h
    · refine ⟨?_, fun e => .inl ⟨h, by rw [e]; exact mns_add h⟩⟩
      rintro (⟨-, e⟩ | ⟨l, -⟩)
      · exact RCA0.cancel _ _ _ (e.trans (mns_add h).symm)
      · exact absurd h (not_le.mpr l)
    · rw [mns_lt h]
      exact ⟨fun e => e.elim (fun e => absurd e.1 (not_le.mpr h)) fun e => e.2, fun e => .inr ⟨h, e⟩⟩⟩
/-- Cases on the last constructor of a source. -/
def dsrc : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => src (v 0) (v 1) (v 2) (v 3) := by unfold src; dff
end
end LogicUnity.CrossRepo.WeakBase.Uni
