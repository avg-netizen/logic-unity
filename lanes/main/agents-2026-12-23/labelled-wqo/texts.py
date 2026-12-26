"""Page texts (labelled-wqo). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('module','lanes/main/cross-root/MODULES.md',
 "In `lean/`, but in no root file:\n",
 "In `lean/`, but in no root file:\n\n- **`RoadLabelledPatterns`** Patterns of order 2 with labels from any WQO, under coverings: WQO for each bounded rank (the depth of ≤₂ is free), and for one ≤₁-chain with no bound. `rank_wqo`, `code_chain_wqo`, `bad_unbounded` *(N:labelled-wqo)* Unbounded rank is open.\n"),
]
LOGTEXT="25 December 2026, labelled-wqo (lane B): patterns of order 2 with labels from any WQO, under coverings that keep order, ≤₁, ≤₂ and labels (the image may have more relations). Proved [Lean, `RoadLabelledPatterns`, standard axioms]: they are WQO for each bounded rank (`rank_wqo`), where the rank bounds the complete binary trees in the forest of ≤₂ and not its depth; patterns that are one ≤₁-chain are WQO with no bound (`code_chain_wqo`, Kruskal without gap condition); bounded depth is a special case, now for labels from any WQO. A bad sequence must have unbounded rank, and no later member has a ≤₂-chain with the list of labels of an earlier one (`bad_unbounded`). Open: unbounded rank, already with two labels; no counterexample by hand or in 3000 random families. The gap theorem with growing levels does not give coverings [hand]. Row 2c does not change, since no coding of tapes by such patterns is proved. Note: lanes/main/agents-2026-12-23/labelled-wqo/NOTE.md."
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
