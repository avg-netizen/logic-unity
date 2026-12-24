# writes the two lists of NOTE.md from Walk.log
import sys; sys.path.insert(0,'.')
from table import table,order
G={'SynDef':('formulas, substitution, truth, bounded formulas, the axioms','—','audit-sentences (compared with Simpson, ch. I)'),
'DrvDef':('the calculus, `Prv`','—','audit-sentences'),
'Model':('structures, `RCA0`, the order of the numbers','1','audit-models (`RCA0` ⇔ the axioms); equivalence with `RCA`: `rca_iff`'),
'Induct':('the pair (x+y)²+x','1.1','audit-models'),
'ClosSeq':('parts of a pair, remainder, finite sequences','1.1','audit-models'),
'FinRec':('"F is a function of the model", x−1, the code of g(0),…,g(B−1)','1.3','audit-finite-1'),
'FinTree':('lists, **trees and embedding**','1.4','audit-finite-1'),
'FinNota':('notations below ε₀, +, ⊙','2.1','audit-finite-1'),
'FinCmp':('expressions, **the comparator** `cE`','2.2, 2.3','audit-finite-1'),
'FinScript':('list functions, sums, scripts, process, read','2.4, 3.1','audit-finite-1'),
'FinSource':('sum_E(s), sources, p⟨n⟩ (`cp`), order of sources','3.2, 3.3','audit-finite-1'),
'FinCanon':('words, digits, tidy, real, **canon** (`can`)','4','audit-finite-1'),
'FinBound':('first i entries, the rest','1.1','audit-finite-1'),
'TapRow':('renamings, fixed rows, T_k, R_k, **print** (`prt`)','5.1–5.3','audit-finite-1'),
'TapParse':('stream, moves, D, **the parser** (`prs`)','5.4','audit-finite-1'),
'TapLegal':('src(U), **canonical code, order**','5.5','audit-finite-1')}
def nm(x): return x.replace('LogicUnity.CrossRepo.','').replace('WeakBase.','').replace('PointerCover.Stack.','').replace('Expr.below_3','Expr').replace('Syn.','').replace('Mixed.','').replace('Normal.','').replace('Parse.','').replace('LogicUnity.TrackA.Raw.','').replace('BOPath.Above.Product.','').replace('BOPath.Above.Words.','')
def it(v): return ', '.join(f"{nm(x)} {a}"+(f' ({e-a+1})' if e>a else '') for a,e,_,x in sorted(v))
def main():
    T=table('M'); o=[]; tot=0;c=0
    o.append('| File `RoadWeakBase…` | What | PROOF.md | Declarations: name, line (number of lines, if more than 1) | Lines | Second reader |\n|---|---|---|---|---|---|')
    for k in order:
        m='LogicUnity.CrossRepo.RoadWeakBase'+k; v=T.pop(m); n=sum(e-a+1 for a,e,_,_ in v); tot+=n;c+=len(v)
        o.append(f'| `{k}` | {G[k][0]} | {G[k][1]} | {it(v)} | {n} | {G[k][2]} |')
    assert not T,T
    o.append(f'| **Total** | | | {c} declarations | **{tot}** | |')
    N=table('N'); new={k:v for k,v in N.items() if 'RoadWeakBase' in k}; old={k:v for k,v in N.items() if k not in new}
    f=lambda d:(sum(len(v) for v in d.values()),sum(e-a+1 for v in d.values() for a,e,_,_ in v))
    p=[f'*New, {f(new)[0]} declarations, {f(new)[1]} lines:* '+'; '.join(f"`{k.replace('LogicUnity.CrossRepo.','')}`: {it(v)}" for k,v in sorted(new.items()))+'.',
       f'*Of the library before, {f(old)[0]} declarations, {f(old)[1]} lines in {len(old)} files:* '+'; '.join(f"`{k.split('.')[-1]}`: {it(v)}" for k,v in sorted(old.items()))+'.']
    return '\n'.join(o),'\n\n'.join(p)
if __name__=='__main__':
    a,b=main(); print(a); print(); print(b)
