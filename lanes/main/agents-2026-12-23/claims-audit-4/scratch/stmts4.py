#!/usr/bin/env python3
# stmts4.py [group ...]: statements of the names cited for 187459a .. b055398 (method of ../../claims-audit-2/scratch/stmts2.py)
import sys
sys.dont_write_bytecode=True
sys.path[1:1]=['/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/claims-audit-2/scratch','/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/claims-audit/scratch']
from stmts2 import path,decls,stmt
G=dict(
B=('UniqNear UniqHalf','place_len place_class place_other cone_floor family_least family_eps again_rank half_tape half_nat gap_unbounded seed_shorter short_outside seed_outside'),
O=('OpsTerm OpsTape OpsCanon OpsArith OpsEx','Ix vl Nz toTe toTe_spec Dig dig_rank InZ tapeZ tapeZ_rank tapeZ_iff inz_iff ordZ_ranks ot_ranks attB_iff inzB_iff termZ canonZ canonZ_in canonZ_rank canonZ_iff canonZ_idem canonE canonE_class tapeO tapeO_rank tapeO_iff tapeO_inj RankIn plusZ plusZ_rank plusZ_in mulZ_rank mulZ_iff powZ_rank powZ_iff ops_canon mul_rank_iff mul_rank_low mul_rank_fin pow_rank_big pow_rank_low square_out four_short power_short square_leaves'),
W=('WqoMkw WqoAsk WqoMkt','treeOf treeOf_spec treeOf_iff treeOf_desc treeOf_rows ownB ownB_wqo ownB_trans ownB_tapes tabOf bldW amW cl_readD treeR treeR_desc treeR_isSome asks lev_congr asks_in treeOf_calls treeOf_cnt cnt lfM0 smM0'),
P=('FastExpo FastLeafs FastAll',"readD' readD'_eq totalE totalE_calls expoT expoT_eq expoT_calls expo_fuel pathF pathF_eq pathF_calls dloop_short leafE leafE_eq blockE blockE_eq expoP_calls famF rootG endF digF runE"),
M=('Main','*'),
T=('Tool ToolMain','*'),
U=('UniqMix FastUse','ScrLow cmpFast cmpFast_eq'),
E=('WqoClass UniqSrc UniqForm WqoTape LeafOut FastRead','canonS_shortest canonS_all canonS_some cl_iff clQ_tree cov_rank innT_outside readD_eq readD_calls'),
)
if __name__=='__main__':
    for g in sys.argv[1:] or G:
        ms,ns=G[g]; print('=====',g)
        if ns=='*': continue
        T_=[(m,)+decls(path(m)) for m in ms.split()]
        for n in dict.fromkeys(ns.split()):
            hits=[(m,L,d) for m,L,ds in T_ for d in ds if d[2]==n or d[2].endswith('.'+n)]
            if not hits: print('--- NOT IN THESE MODULES:',n); continue
            for m,L,d in hits:
                doc,o=stmt(L,d[0],d[1]); print(f'--- {m}:{d[0]+1}'); print('\n'.join(doc+o)[:1500])
