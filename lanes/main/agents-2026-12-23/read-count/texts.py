"""Repairs and page texts (read-count). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
A='lanes/main/agents-2026-12-23/'
C=A+'count-two/NOTE.md'
T=[
('sums',C,
 "Take a list l in the sequence after which the first p entries no longer change. In l only finitely many entries a follow, say m; then l ends or goes on with a smaller entry.",
 "Take a list l in the sequence such that from l on the first p + 1 entries no longer change. In l the entry at place p is a, and from there on only finitely many entries a follow, say m; then l ends or goes on with a smaller entry."),
('maps',C,
 "For well-orders j is unique: at the least x with j(x) ≠ j′(x) both images would fail to be initial. So the maps commute. |",
 "For well-orders j is unique: at the least x with j(x) ≠ j′(x) one of the two images would fail to be initial. So the maps commute. In general j is not arithmetical in N and S. But if N and S are in a β₂-model M, then j is in M, too. All notions of section 2 are invariant under isomorphisms, in ACA₀ for a given isomorphism (`../read-count/NOTE.md`, section 3). |"),
('chain',C,
 "| the state is an index i of M. The relation",
 "| the state is an index i of M, together with an index of the initial embedding of the model before it. So the chain exists as one set (Nₙ, jₙ). The relation"),
('pigeonhole',C,
 "`choose! B` is over infinitely many y, but is used for the finitely many y in Y. |",
 "`choose! B` is over infinitely many y, but is used for the finitely many y in Y. The last clause of the statement speaks of all structures S; in T read instead: y realizes P, and F contains the parameters of P. |"),
('sources',C,
 "- for each new q a finite list of sources for R2 (`Inv.bas`), and the pairs from P2.",
 "- for each new q a finite list of sources for R2, old (`Inv.bas`) or new, and the pairs from P2."),
('program',A+'count-program/NOTE.md',
 "The count is [hand], no second reader;",
 "The count is [hand], read twice (`../read-count/NOTE.md`);"),
('patterns',A+'patterns-text/TEXT.md',
 "the count of the strength is by hand, lemma by lemma after the Lean proof, N:count-two]",
 "the count of the strength is by hand, lemma by lemma after the Lean proof, read twice, N:count-two, N:read-count]"),
('details','ROADMAP-DETAILS.md',
 "(N:count-two; for the computable orders of the program themselves N:count-program)",
 "(N:count-two; for the computable orders of the program themselves N:count-program; second reading of both N:read-count, with small repairs)"),
]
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
