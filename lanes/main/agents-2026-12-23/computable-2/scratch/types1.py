exec(open('gen.py').read())
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
old=open(L+'RoadCrossRootMainCompType.lean').read()
hdr=old[:old.index("/-! ### ")]
hdr=hdr.replace("\n/-- `Step`, with the encoding of `RoadCrossRootMainOpen`. -/\n","")
if "unnecessarySeqFocus" not in hdr: hdr=hdr.replace("set_option linter.unusedVariables false","set_option linter.unusedVariables false\nset_option linter.unnecessarySeqFocus false\nset_option linter.unreachableTactic false\nset_option linter.unusedTactic false")
T=hdr
T+=gen('Ordering','ord',[('lt',[]),('eq',[]),('gt',[])])
T+=gen('Case','case',[('zero',[]),('del',[]),('successor',[]),('limit',[]),('M',[])])
T+=gen('Walk.DState','dst',[('mk',['List Walk.Step','Calc.Digits','Pat'])])
T+=gen('Calc.Line','line',[('mk',['ℕ','Pat','Pat','Pat'])])
T+=gen('Calc.Gen.Op','gop',[('opn',[]),('cls',[]),('inn',[])])
T+=gen('Calc.Gen.Dir','dir',[('l',[]),('r',[]),('c',[]),('s',[])])
T+=gen('Compose.Op','cop',[('exp',[]),('mul',[]),('pow',[])])
T+="""@[rcomp] theorem c_DState_walk : Computable fun p : Walk.DState => p.walk := (Computable.fst.comp dst_view_comp).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_DState_pre : Computable fun p : Walk.DState => p.pre := (Computable.fst.comp (Computable.snd.comp dst_view_comp)).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_DState_block : Computable fun p : Walk.DState => p.block := (Computable.snd.comp (Computable.snd.comp dst_view_comp)).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_idx : Computable fun p : Calc.Line => p.idx := (Computable.fst.comp line_view_comp).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_left : Computable fun p : Calc.Line => p.left := (Computable.fst.comp (Computable.snd.comp line_view_comp)).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_right : Computable fun p : Calc.Line => p.right := (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp line_view_comp))).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_body : Computable fun p : Calc.Line => p.body := (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp line_view_comp))).of_eq fun p => by cases p; rfl
"""
T+="end LogicUnity.CrossRepo.RoadCrossRoot.Comp\n"
open(L+'RoadCrossRootMainCompType.lean','w').write(T)
