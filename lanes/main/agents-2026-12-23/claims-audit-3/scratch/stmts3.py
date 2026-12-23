#!/usr/bin/env python3
# stmts3.py [group ...]: statements of the names cited for the commits after cb5b239 (method of ../../claims-audit-2/scratch/stmts2.py)
import sys
sys.dont_write_bytecode=True
sys.path.insert(1,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/claims-audit-2/scratch')
from stmts2 import path,decls,stmt
G=dict(
N=('WqoCore WqoCanon WqoFac WqoStep WqoParse WqoNormal WqoFine WqoNormalEx','Rw_canon canon_canon reading_canon stepOf stepOf_iff Good Ok chk chk_iff pw pw_word pw_iff fac fac_product fac_prod Fm peelT peel_some peel_none nfT Tr.nf nf_tape nf_iff nf_rows nf_inj work work_le kids_tot formLe emb_iff covF covF_refl_iff covF_trans covF_antisymm covF_wqo covF_rank covF_strict formLe_wqo form_not_ranks subL_eq top_three top_letter top_leaf work_three peel_app nf_over'),
S=('UniqCost UniqLower UniqLow UniqShort UniqForm','start_not_least stub_short src_short nN cE cD Tr.Long Wd.Long LongLits Tr.lower tapeS tapeS_least canonS canonS_class canonS_sound canonS_iff canonS_idem canonS_least canonS_all short_plain'),
LL=('UniqWay UniqLean UniqExpo UniqMix UniqSrc','flat_len cone_len pathLeaf_short leanR leanR_eval leanR_wt score_short expo_fit read_fit cut_short eps_short mixed_len describe_short leaf_short coef_lt form_mv sO_form src_len longLits Tr.long canonS_shortest tapeS_shortest'),
F=('FastTab FastProg FastStep FastPure FastWord FastRun FastForm FastCut FastWd FastRead FastUse','Mem Mem.tk Tab Tab.ask readM readD readN readD_eq readD_calls readD_class fastTreeBase cmpR cmpR_eq cmpFast cmpFast_eq covR_eq canonR_eq pickR pickR_eq Run Wd.step_at Wd.in_steps bodyV_eq keys_card fam_card liftF tick'),
K=('WqoAmt WqoLet WqoSound WqoSnd WqoTop WqoComp WqoFind WqoAns WqoCls WqoClass WqoClassEx','ExaR ExaS TestP Tests keyG letG am top amount_iff amount_isSome marker_forced cap_marker no_amount amount_rows marker_wrong lev cl cl_iff cl_tree lev_agree cl_nf smT lfT clT clT_iff class_iff descT_exact clT_exact clQ clQ_tree finds rejects step_no_eps'),
M=('Main','*'),
T=('Tool','answer_means look_invalid look_small look_base look_outside wide_yes wide_no wide_halts askR_eq Found.ranks order_spec order_lt order_eq order_gt same_canon leafR_eq in_iff note_lt base_ge'),
X=('LeafSame LeafJoin LeafRest LeafOut LeafAsk TreeOrd TreeJoint WqoTape ComposeRCompare GenDesc GenOrd','decRankedZ decOrdK OrdZ OrdL ordL_iff askF_mono cov cov_eq sum_is sum_between epsT_in epsT_outside pureD_rank asExpr_some'),
)
if __name__=='__main__':
    for g in sys.argv[1:] or G:
        ms,ns=G[g]; print('=====',g)
        if ns=='*': continue
        T=[(m,)+decls(path(m)) for m in ms.split()]
        for n in dict.fromkeys(ns.split()):
            hits=[(m,L,d) for m,L,ds in T for d in ds if d[2]==n or d[2].endswith('.'+n)]
            if not hits: print('--- NOT IN THESE MODULES:',n); continue
            for m,L,d in hits:
                doc,o=stmt(L,d[0],d[1]); print(f'--- {m}:{d[0]+1}'); print('\n'.join(doc+o))
