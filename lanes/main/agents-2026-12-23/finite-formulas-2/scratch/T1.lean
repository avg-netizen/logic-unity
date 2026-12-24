import LogicUnity.CrossRepo.RoadWeakBaseLinDfn
import LogicUnity.CrossRepo.RoadWeakBaseFinSum
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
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
      | with_reducible apply DfF.ite
      | with_reducible apply DfF.sel
      | with_reducible apply DfF.onum
      | with_reducible apply DfO.ite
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
      | with_reducible apply Df.ex)


noncomputable section
axiom X : DfO (n := 2) (k := 0) fun _ _ v _ => cN (v 0) (v 1)
example : DfO (n := 3) (k := 0) fun _ _ v _ => cN (v 0) (ex (v 2)) := by
  apply DfO.app2 X
  all_goals sorry
example : DfO (n := 3) (k := 0) fun _ _ v _ => cN (v 0) (ex (v 2)) := by
  apply DfO.app2 (A := fun _ _ a b => cN a b) X
  all_goals sorry
def df_cO : DfO (n := 2) (k := 0) fun _ _ v _ => cO (v 0) (v 1) := by unfold cO; dff
example : DfO (n := 3) (k := 0) fun _ _ v _ => cO (v 0) (ex (v 2)) := by
  apply DfO.app2 df_cO
  all_goals sorry
set_option maxHeartbeats 40000 in
example : DfF (n := 2) (k := 1) fun 𝔐 _ v V => onum (ofnum (vl2 (V 0).1 (hd (v 0)) (hd (v 1)))) := by dfr
set_option maxHeartbeats 40000 in
example : DfF (n := 2) (k := 1) fun 𝔐 _ v V => onum (sel (ofnum (vl2 (V 0).1 (hd (v 0)) (hd (v 1)))) .lt .eq .gt) := by dfr
set_option maxHeartbeats 40000 in
example : DfF (n := 2) (k := 1) fun 𝔐 _ v V => onum (sel (cO (v 0) (v 1)) .lt .eq .gt) := by dfr [DfO.app2 (A := fun _ _ a b => cO a b) df_cO]
end
end LogicUnity.CrossRepo.WeakBase.Uni
