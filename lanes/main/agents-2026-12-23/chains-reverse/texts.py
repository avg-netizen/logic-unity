"""Page texts (chains-reverse). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
A='lanes/main/agents-2026-12-23/'
X=A+'additive-text/TEXT.md'
T=[
('all-k',X,
 "This is as it must be. With step A and C the supremum of their types is |T₂|, so T₂ cannot prove it.",
 "This is as it must be. With step A and C the supremum of their types is |T₂|, so T₂ cannot prove it, not even with true Σ¹₁ sentences added. Let W be this statement, \"every C_k^∞ is well-ordered\". It is a true Π¹₁ sentence on explicit computable orders; T₂ proves each instance and not the whole. Over ACA₀, W follows from the reflection principle \"every Π¹₁ sentence provable in T₂ is true\", and with one true Σ¹₁ sentence added, which expresses the equality of the ordinals, W is equivalent to it [hand; N:chains-reverse]. Whether ACA₀ alone proves the equivalence depends on whether the outside proof of (C) can be carried out there; this is open here."),
('question',X,
 "and that *(down)* and *(up)* are used without comprehension for them (6.3).",
 "and that *(down)* and *(up)* are used without comprehension for them (6.3). And: is \"every C_k^∞ is well-ordered\" equivalent over ACA₀ to Π¹₁ reflection for Π¹₂-CA₀ (6.6)?"),
('details','ROADMAP-DETAILS.md',
 "second reading of both N:read-count, with small repairs)",
 "second reading of both N:read-count, with small repairs; that all of them are well-ordered is not provable there, and is equivalent to Π¹₁ reflection for Π¹₂-CA₀ over ACA₀ with a true Σ¹₁ sentence added [hand], over ACA₀ alone open, N:chains-reverse)"),
]
LOGTEXT="25 December 2026, chains-reverse (lane B): the strength of W, \"for every k the computable order C_k^∞ is well-ordered\", by hand. Over ACA₀, Π¹₁ reflection for Π¹₂-CA₀ gives W, and W gives that expansion of matrices with three rows always ends (the Lean step from matrices to the core works inside C_k^∞, with betweenness and the two reflection rules). With one true Σ¹₁ sentence added, the ordinal equality, W and the reflection principle are equivalent. Over ACA₀ alone this is open: it needs a finite form (U) of the outside upper bound, provable in ACA₀; we know the outside proof only from its description. Set parameters add nothing. A Π⁰₂ form (no primitive recursive descending sequence; a form with slow descent; a game on matrices with three rows) follows from the 1-consistency of Π¹₂-CA₀; that Π¹₂-CA₀ does not prove it is conditional on (U). For n = 1 the count for order 1 is still only a sketch. Page texts proposed in `texts.py`. Note: lanes/main/agents-2026-12-23/chains-reverse/NOTE.md."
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
