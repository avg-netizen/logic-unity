"""Page texts (labelled-wqo). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('module-2','lanes/main/cross-root/MODULES.md',
 "`rank_wqo`, `code_chain_wqo`, `bad_unbounded` *(N:labelled-wqo)* Unbounded rank is open.\n",
 "`rank_wqo`, `code_chain_wqo`, `bad_unbounded` *(N:labelled-wqo)* Unbounded rank is open.\n- **`RoadLabelledSpine`** One ≤₁-chain with ≤₁-maximal leaves of a second label: WQO under coverings with no bound, if all leaves lie on one side of the chain; for bounded alternation with labels from any WQO. `left_spine_wqo`, `right_spine_wqo`, `alt_wqo` *(N:labelled-wqo, NOTE-2)* Two kinds of leaves with no bound are open.\n"),
]
LOGTEXT="25 December 2026, labelled-wqo-2 (lane B): patterns of order 2 whose points a form one ≤₁-chain, with any forest for ≤₂, and whose points b are ≤₁-maximal and hang on this chain. Proved [Lean, `RoadLabelledSpine`, standard axioms]: WQO under coverings that keep both labels, with no bound on depth or rank, if the points b all come before the next point of the chain (`left_spine_wqo`) or all after the chain (`right_spine_wqo`). The main step holds for labels from any WQO on all points if the alternation is bounded (`alt_wqo`); large alternation covers everything only when there is one kind of leaf. Open: leaves on both sides (this would follow from the case of two kinds of leaves on one side [hand]), and two kinds of leaves. No counterexample in 12000 families in which the reach of the leaves changes along the sequence. Note: lanes/main/agents-2026-12-23/labelled-wqo/NOTE-2.md."
if __name__=='__main__':
    bad=0; B={}
    for k,f,a,b in T:
        B.setdefault(f,open(R+f).read())
        n=B[f].count(a)
        if n!=1: bad+=1; print('NOT ONCE',n,k,f,a[:60])
        B[f]=B[f].replace(a,b)
        if '--show' in sys.argv: print(k,f,'\nOLD',a,'\nNEW',b,'\n')
    print('checked',len(T),'bad',bad)
    if '--apply' in sys.argv and not bad:
        for f in B: open(R+f,'w').write(B[f])
