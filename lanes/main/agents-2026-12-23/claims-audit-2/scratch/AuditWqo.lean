import LogicUnity.CrossRepo.RoadCrossRootWqoSyn
import LogicUnity.CrossRepo.RoadCrossRootWqoMono
import LogicUnity.CrossRepo.RoadCrossRootWqoKruskal
import LogicUnity.CrossRepo.RoadCrossRootWqoOrder
import LogicUnity.CrossRepo.RoadCrossRootWqoEx
import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootWqoForce
import LogicUnity.CrossRepo.RoadCrossRootWqoPick
import LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx
import LogicUnity.CrossRepo.RoadCrossRootWqoMark
import LogicUnity.CrossRepo.RoadCrossRootWqoCore
import LogicUnity.CrossRepo.RoadCrossRootWqoRead
import LogicUnity.CrossRepo.RoadCrossRootWqoForm
import LogicUnity.CrossRepo.RoadCrossRootWqoReadEx
import LogicUnity.CrossRepo.RoadCrossRootWqoCanon
open Lean
/-- Visit every constant reachable from the stack once; return the visited axioms. -/
partial def visitAll (env : Environment) (stack : Array Name) : Nat × Array Name := Id.run do
  let mut st := stack
  let mut seen : NameHashSet := {}
  let mut ax : Array Name := #[]
  while st.size > 0 do
    let n := st.back!
    st := st.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => ax := ax.push (`MISSING ++ n)
    | some c =>
      if c matches .axiomInfo _ then ax := ax.push n
      for m in c.getUsedConstantsAsSet do
        unless seen.contains m do st := st.push m
      if let .opaqueInfo o := c then
        for m in o.value.getUsedConstantsAsSet do
          unless seen.contains m do st := st.push m
  return (seen.size,ax)
run_cmd do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootWqoSyn,`LogicUnity.CrossRepo.RoadCrossRootWqoMono,`LogicUnity.CrossRepo.RoadCrossRootWqoKruskal,`LogicUnity.CrossRepo.RoadCrossRootWqoOrder,`LogicUnity.CrossRepo.RoadCrossRootWqoEx,`LogicUnity.CrossRepo.RoadCrossRootWqoTape,`LogicUnity.CrossRepo.RoadCrossRootWqoForce,`LogicUnity.CrossRepo.RoadCrossRootWqoPick,`LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx,`LogicUnity.CrossRepo.RoadCrossRootWqoMark,`LogicUnity.CrossRepo.RoadCrossRootWqoCore,`LogicUnity.CrossRepo.RoadCrossRootWqoRead,`LogicUnity.CrossRepo.RoadCrossRootWqoForm,`LogicUnity.CrossRepo.RoadCrossRootWqoReadEx,`LogicUnity.CrossRepo.RoadCrossRootWqoCanon]
  let mut total := 0
  let mut all : Array Name := #[]
  for m in mods do
    match env.getModuleIdx? m with
    | none => logInfo m!"NO MODULE {m}"
    | some i =>
      let cs := env.header.moduleData[i.toNat]!.constNames
      let own := cs.filter fun c => match env.find? c with | some (.axiomInfo _) => true | _ => false
      if own.size > 0 then logInfo m!"AXIOM DECLARED in {m}: {own}"
      total := total+cs.size
      all := all ++ cs
  let (k,ax) := visitAll env all
  logInfo m!"modules {mods.length}, declarations {total}, constants reached {k}, axioms reached {ax}"
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sp.le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.inS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.inW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tmLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.oLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_refl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le_refl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le_act
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.good_pair
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.TapeLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.TapeLe.rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.PEmb
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_part
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_refused
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.not_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_trees
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_refl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_equiv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_refl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_antisymm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowsLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.own
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pickTr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pickTr_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pickTr_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.own_refl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.own_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.own_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.own_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.own_tapes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_cat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_leaf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.only_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.sum_pos
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.grow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_not_trees
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_not_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.trees_not_cov
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.le_marks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.nf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.core
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.tags_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.marks_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Rw_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.reading
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.step_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.steps_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.wd
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Ext
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tree_reading
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape_form
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stub_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.marker_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stub_apart
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_cat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_ovov
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_inn
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_empty
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_ptr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_mk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_cls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_leaf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.product_assoc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.catN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.ovN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.mkN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Rw.canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.catN_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.ovN_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.mkN_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.canon_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.catN_assoc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.ovN_ovN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.mkN_mkN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Rw_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.canon_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.den_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.reading_canon
