#!/usr/bin/env python3
# stmts2.py [group ...]: statements of the names cited in the CROSS-ROOT paragraphs and notes added after 0540772 (method of ../../claims-audit/scratch/stmts.py)
import re,sys
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/claims-audit/scratch')
sys.dont_write_bytecode=True
from stmts import path,D as DECL
def decls(p): # as in stmts.py, with `mutual ... end` kept off the namespace stack
    L=open(p).read().split('\n'); out=[]; ns=[]
    for i,l in enumerate(L):
        a=re.match(r'^namespace\s+(\S+)',l)
        if a: ns.append(('n',a[1]))
        elif re.match(r'^((noncomputable )?section|mutual)\b',l): ns.append(('s',''))
        elif re.match(r'^end\b',l) and ns: ns.pop()
        d=DECL.match(l)
        if d: out.append((i,d[1],d[2],'.'.join(x for k,x in ns if k=='n')))
    return L,out
def stmt(L,i,kind):
    o=[];d=0
    for j in range(i,min(i+45,len(L))):
        l=L[j]
        if j>i and l.strip()=='' and kind!='mutual': break
        if j>i and re.match(r'^(theorem|lemma|def|noncomputable|private|end|/--|instance|structure|inductive)\b',l): break
        if kind in('theorem','lemma'):
            m=re.search(r':=\s*(by\b.*)?$',l) or re.search(r'\s:=\s',l)
            if m: o.append(l[:m.start()].rstrip()); break
        o.append(l)
    k=i-1;doc=[]
    if k>=0 and L[k].rstrip().endswith('-/'):
        while k>=0:
            doc.insert(0,L[k])
            if L[k].startswith('/--'): break
            k-=1
    return doc,o
G=dict(
B1=('BasesBlock BasesName BasesShift BasesRun','CompositeAt Blk Jumps Supported nameB nameB_sound nameB_settles nameB_halts nameB_cmp compositeAt_eps CompositeAt.mono CompositeAt.ranked lifted denotes_lifted nameLifted_settles nameLowered_settles composite_lifted eps_height height_stage height_deriv composite_named deriv_beyond'),
W1=('WqoSyn WqoMono WqoKruskal WqoOrder WqoEx','Tr.le Sp.le Wd.le Tr.inS Tr.inW tmLe oLe Tr.le_refl Tr.le_trans Tr.le_wqo Wd.le_wqo Wd.le_refl Wd.le_trans Tr.le_rank Tr.le_cmp Wd.le_act good_pair tape_wqo TapeLe TapeLe.rank PEmb plain_part plain_letter plain_refused not_ranks gTree_wqo'),
L1=('LeafCount LeafNav LeafDigits LeafPath LeafTree LeafRun LeafEx','validBound tapeFuel rowsFuel budget treeBase_iff treeD_budget decTreeBase descT descT_iff descT_class treeT treeT_eq cmpT cmpT_spec cmpT_class linear digitsOf_enough over_child omega_out seed_cut_out mix_lt_let smallG_enough leafG_enough'),
P1=('PureNorm PureTop PureLow PureWord PureTree PureRows PureHole PureNot PureEx','Tr.Pure Wd.Pure Tr.Fit Wd.Fit Tr.Soft Wd.Soft not_redundant hole_last_word redundant_fit redundant_ptr amount_not_fine amount_plain holeT holeT_desc holeT_not_fit inc_mono inc_up soft_amount key_tri word_ref San lowA'),
U1=('UniqCut UniqMixed UniqTree UniqImage UniqRead UniqOut','canonG_outside attained_iff class_ranks succ_out empty_out outer_out canonW canonT canonW_sound canonW_settles canonW_iff canonW_idem treeW tapeW Att HeldS Tr.her outerE pureD emptyE TreeIn'),
W2=('WqoTape WqoForce WqoPick WqoTapeEx','cov cov_trees cov_class cov_refl_iff cov_trans cov_wqo cov_rank cov_equiv covT covT_refl_iff covT_trans covT_antisymm covT_wqo covT_rank rowsLe own pickTr pickTr_iff pickTr_spec own_refl_iff own_trans own_wqo own_rank own_tapes split_cat split_row split_leaf split_cap only_ranks sum_pos Tr.grow cov_not_trees cov_not_ranks trees_not_cov le_marks'),
L2=('LeafAsk LeafHalt LeafChain LeafLong LeafNamed','leafF askF OrdL Ends askF_mono askF_sound askF_in askF_ordL askF_halts OrdZ.toL readF_iff cmpF cmpF_spec cmpF_class cmpL cmpL_spec decRanked decOrdL decAll nameL nameL_spec treeL_spec M_length_le growL uch uch_length uch_ends chain_images uniform_moves OrdZ.chain OrdL.chain t4_chain moves_three moves_four n4_out'),
U2=('UniqTotal UniqFlat UniqPat UniqLit UniqStay','canonF canonF_class canonF_sound canonF_rank canonF_iff canonF_idem canonF_canonW tapeD_in Fr frS canonG_in tapeD_lc seed_short tapeW_long tapeD_pt word_flat flat_lo'),
B2=('BasesNext BasesStep BasesExt BasesZeta','nextOf nextOf_window nextR nextR_sound nextR_settles nextR_covers next_exists fullTab_exists TableOk firstTab stdTab stdTab_band stdTab_double Band Band.next Feeds pair_gap BlkN CompositeN RulesOk nameN_sound nameN_settles nameN_cmp step_settles own_step derived_step eps_step dBase_step zetaStep_is zetaWalk_rank coreStep_is zeta_absorbs zetaStep_ne zetaStep_miss zeta_gap products_named'),
L3=('LeafSame','ordL_iff expo_iff decAssembled leafF_iff ordZ_iff decRankedZ decOrdZ cmpZL cmpZL_spec cmpF_classZ OrdZ.joint OrdZ.name'),
P2=('PureRed PureTape PureMin PureIff PureFam PureAll','Enough Tr.Built Wd.Built enough_iff red_tree red_inc hi_not_redundant hi_each hi_numbers nst_hi pure_iff_fit Tr.fit_of_pure fit_not_necessary holeH_rows holeH mkT ovT puT hi1T famT longT cutT'),
W3=('WqoMark WqoCore WqoRead WqoForm WqoReadEx','Co Wd.nf Wd.core Wd.tags_unique Wd.marks_eq Rw Rw_iff reading step_unique steps_same Tr.low Tr.wd Same Ext tree_reading tape_form stub_unique marker_free stub_apart twin_cat twin_ovov twin_cap twin_inn twin_letter twin_empty twin_ptr twin_mk twin_cls twin_row twin_leaf'),
C3=('WqoCanon','*'),
B3=('BasesTerm BasesArith BasesPower BasesTable BasesTimes BasesPowerRun','AtomsOk Cl cl_op opR expR opR_sound opR_only opR_settles expR_iff cl_eps cl_all_iff atomTab atomTab_ok Opens cl_low cl_pos cl_run cl_next cl_gap BlkP CompositeP nameP_sound nameP_settles nameP_cmp products_settle BlkN.cl zeta_times zetaMul_is zetaMul_old zetaPow_is zetaMul_order mulT_spec opowT_spec pTape_block pTape_place'),
L4=('LeafIn LeafOut LeafCls LeafJoin LeafRest','joint_not_ordZ mixed_tree TreeIn.ordZ pure_clear MRow.tree MixIn.tree path_outside gap_outside epsT_outside innT_outside RowOn.gen goodBase_split covered_split OrdZ.lead zr_lt_move OrdK GapT gap_in OrdZ.toK decOrdK cmpK_spec nameOf_spec OrdK.low decCls wideZ_split RestK OrdR joint_split cmpR_spec decOrdR innT_rest innT_out epsT_path ChainIn SelfClosing ReadIn WideK'),
)
if __name__=='__main__':
    for g in sys.argv[1:] or G:
        ms,ns=G[g]; print('=====',g)
        T=[(m,)+decls(path(m)) for m in ms.split()]
        if ns=='*': ns=' '.join(d[2] for _,_,ds in T for d in ds)
        for n in dict.fromkeys(ns.split()):
            hits=[(m,L,d) for m,L,ds in T for d in ds if d[2]==n or d[2].endswith('.'+n)]
            if not hits: print('--- NOT IN THESE MODULES:',n); continue
            for m,L,d in hits:
                doc,o=stmt(L,d[0],d[1]); print(f'--- {m}:{d[0]+1}'); print('\n'.join(doc+o))
