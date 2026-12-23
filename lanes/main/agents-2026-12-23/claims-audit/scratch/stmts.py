#!/usr/bin/env python3
# stmts.py [group ...]: for each name cited in the CROSS-ROOT row, find the declaration in the modules of its entry and print the statement.
import re,sys,glob,os
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
G=[ # id, modules (after RoadCrossRoot, or full Dot name), names
('L1','Limit LimitMissed','missed_outside transFirst_missed'),
('L2','LimitForm LimitShapes LimitClose LimitTwin LimitIter LimitInner LimitExpr LimitLetter LimitMember','limit_split limit_classified allCode5 closingG_led closingG_chain self_law all_law5 limitLaw_of_rest5 SegE.close inc_omega inner_close'),
('I1','Inc IncStep IncIndex Window WindowSpend Named','window_exists named_ready spend_total run_move omega_chain increment_named step_increment_named step_spend exprG_law exprG_led exprG_names expr_first indexG_law indexG_led eps_words_named inner_named all_law7 limitLaw_of_rest7'),
('I2','IncSum IncSame IncWord IncEps IncFixed IncReader','snoc_not_mixed nameHead_hits same_rank sameG_law head_fixed fixed_rank fixG_law incCnf_spec word_rank wordG_law written_fed epsG_law innerG_law epsC_law innerC_law reader_composite all_law11 limitLaw_of_rest11'),
('I3','IncIdx IncAll IncJunk IncInner','idx_spec all_rank allW_law one_function_law inner_gen innerW_law all_law13 limitLaw_of_rest13 jstar_outside kstar_outside junk_rank'),
('I4','IncStem IncOmega IncSplit','third_shape_junk nodel_limit_split omega_children omega_sup mstar mbody_root mstar_times mstar_first mstar_second allCode13'),
('W1','Walk WalkCut WalkRun WalkTrans WalkLess','nameChild_code ltName_code seed_forced nameFor nameFor_sound nameFor_complete comparisonC seed_run move_run moveSeed_run twin_run first_translated missed_translated'),
('W2','WalkCompile WalkExec WalkHalt WalkNormal WalkNormalRun','transMixedR transMixedR_sound transMixedR_total transMixedR_agrees first_exec letter2_exec executed_order navD_halts navD_decides qiNormalizeC qiNormalizeC_unique raise_not_root_zero'),
('W3','WalkLimit WalkLimitRun WalkAll WalkAllRun WalkEnd WalkName WalkNameRun','sameGR_law allWR_law missed_exec endpointE_iff comparisonE nameR nameR_sound nameR_halts nameR_cmp mixed_pair'),
('W4','WalkSmall WalkParse WalkParseRun WalkNameQ WalkNameQRun','pickQ_sound parseE allWP_free allWP_law p_cap2 p_cap3 p_sx p_five p_six p_raise nameQ across_kinds'),
('W5','WalkImage WalkParseComplete WalkInverse','parse_complete allWP_class_law kinds_image unK_complete stepS_complete allWS_law both_exec'),
('D','DigitsOf DigitsHalt DigitsSum DigitsRun','digitsOf digitsOf_sound digitsOf_halts timesOmegaR addR backR timesOmegaR_sound timesOmegaR_settles addR_sound addR_settles backR_sound backR_settles nameOfCut_settles'),
('C','ComposeRTerm ComposeRIndex ComposeRTape ComposeRPlace ComposeRRead ComposeRComplete ComposeRName ComposeREntry ComposeRRun ComposeRCompare','nameC nameC_sound nameC_halts pTape_place termName_halts nameR nameR_sound nameR_halts'),
('J','JointParts JointProgram JointRest JointWide','sum_parts omega_part parts_induction nameJ law_extends translator_of_primes closure_larger Prime.shape'),
('S','SymFine SymWrite SymDesc SymRead SymName SymCode SymJoint','SymBase symD_sound SymBase.found symC_sound symC_settles Desc.unique cmpT_total covered13_extends nameS_total iterated_larger'),
('G','GenDesc GenWord GenStage GenSyn GenName GenBudget GenParse GenCut GenFast GenRead GenOrd GenJoint GenExact DotCrossRootGapAll','Syn.reads readG_iff cutOf_spec nameC_total name_total translator_rest cmpV_total parts_of_describable'),
('M','MixLaw MixSyn MixRead MixFast MixJoint MixAll MixEx GenGap GenIff','Pass.close MRow.reads small_row nameM_total nameU_total describable_iff'),
('T','TreeMove TreeSyn TreeRead TreeFast TreeAll TreeOrd TreeJoint TreeEx','every_row treeD_iff cmpZ_total nameZ_total'),
('P','PtrLaw PtrRead PtrEx','Moves.ptr nameY_total'),
('W','WriteTape','tapeD tapeD_reads canonG canonG_iff'),
('O','OverLaw OverStep OverEx TreeAll','Pass.over every_over'),
('N','NestLaw NestRank NestEx','Moves.nest'),
('H','HighLaw HighRank HighRow HighFlat HighEx TreeAll','Moves.high every_high'),
('A','AnyLaw AnyRank AnyFlat AnyEx TreeAll','Moves.cut mk_amount every_cut'),
('R','RepLaw RepEx','Moves.rep'),
('X1','SameLaw SameEx','Moves.same'),
('X2','SameDrop SameNorm','drop_word drop_cap one_pointer'),
('X3','SameOrder','row_lt_iff mix_row'),
('X4','SameBack SamePlan','Moves.every'),
('X5','SameExp','exN Moves.all_rows'),
('X6','SameRank','rows_rank rows_lt_iff'),
('X7','SameLex','rowE_lt_iff'),
('X8','SameTwo','rowE_order'),
('X9','SamePlain','plain_amount plain_row'),
('X10','SameShort','rows_short canon_short'),
]
D=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |unsafe )*(theorem|lemma|def|abbrev|structure|inductive|instance)\s+(\S+)')
def path(m): return R+(m if m.startswith('Dot') else 'RoadCrossRoot'+m)+'.lean'
def decls(p):
    L=open(p).read().split('\n'); out=[]; ns=[]
    for i,l in enumerate(L):
        a=re.match(r'^namespace\s+(\S+)',l)
        if a: ns.append(('n',a[1]))
        elif re.match(r'^(noncomputable )?section',l): ns.append(('s',''))
        elif re.match(r'^end\b',l) and ns: ns.pop()
        d=D.match(l)
        if d: out.append((i,d[1],d[2],'.'.join(x for k,x in ns if k=='n')))
    return L,out
def stmt(L,i,kind):
    j=i; o=[]
    while j<len(L):
        o.append(L[j])
        if kind in('theorem','lemma') and re.search(r':=(\s*by)?\s*$|:= ',L[j]): break
        if j>i and L[j].strip()=='' : break
        if j-i>28: break
        j+=1
    k=i-1; doc=[]
    if k>=0 and L[k].rstrip().endswith('-/'):
        while k>=0:
            doc.insert(0,L[k])
            if L[k].startswith('/--'): break
            k-=1
    return doc,o
if __name__=='__main__':
    want=sys.argv[1:]
    for gid,ms,ns in G:
        if want and gid not in want: continue
        print('=====',gid)
        T=[(m,)+decls(path(m)) for m in ms.split()]
        for n in ns.split():
            hits=[(m,L,d) for m,L,ds in T for d in ds if d[2]==n or d[2].endswith('.'+n) or (d[3]+'.'+d[2]).endswith('.'+n)]
            if not hits: print('--- NOT FOUND in entry modules:',n); continue
            for m,L,d in hits:
                doc,o=stmt(L,d[0],d[1]); print(f'--- {m}:{d[0]+1} [{d[3].replace("LogicUnity.CrossRepo.","")}]'); print('\n'.join(doc+o))
