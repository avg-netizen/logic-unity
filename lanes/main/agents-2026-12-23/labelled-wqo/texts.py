"""Page texts (labelled-wqo). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('module-3','lanes/main/cross-root/MODULES.md',
 "*(N:labelled-wqo, NOTE-2)* Two kinds of leaves with no bound are open.\n",
 "*(N:labelled-wqo, NOTE-2)*\n- **`RoadLabelledLeaves`** One ≤₁-chain without labels, with ≤₁-maximal leaves on both sides that have labels from any WQO: WQO under coverings with no bound on depth or rank. `spine_code_wqo`, `spine_finite_wqo`, `leaf_label_wqo` *(N:labelled-wqo, NOTE-3)* Open with no bound: labels on the chain, and patterns that are not on one ≤₁-chain.\n"),
]
LOGTEXT="25 December 2026, labelled-wqo-3 (lane B): patterns of order 2 with one ≤₁-chain of points without labels, any forest for ≤₂, and ≤₁-maximal leaves on both sides of the chain. Proved [Lean, `RoadLabelledLeaves`, standard axioms]: WQO under coverings with no bound on depth or rank, with labels of the leaves from any WQO (`spine_code_wqo`), and for any finite number of leaf labels kept exactly (`spine_finite_wqo`). The induction is on the set of labels, for words on a base with letters from any WQO: up to the first moment at which all labels have been met one label is missing, and after it the number of repetitions is smaller. Open with no bound: labels on the chain, and patterns that are not on one ≤₁-chain. Row 2c does not change. Note: lanes/main/agents-2026-12-23/labelled-wqo/NOTE-3.md."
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
