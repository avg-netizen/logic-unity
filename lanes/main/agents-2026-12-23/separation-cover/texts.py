"""Proposed texts (separation-cover). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
X='lanes/main/weak-base/EXPOSITION.md'
T=[
('ROADMAP.md',"and ACA₀ does not derive the converse [Lean, from one hypothesis: `msep_of`; the hypothesis from quoted theorems, as below; no second reader yet; N:cover-order];",
 "and ACA₀ does not derive the converse, nor foSent ⟹ KT(Σ) (`MSepG.msep`, `MSepG.msep_kt`) [Lean, no hypothesis left; no second reader yet; N:cover-order, N:separation-cover], for ACA₀ with induction for all formulas not shown;"),
('ROADMAP-DETAILS.md',"The converse foSent ⟹ covcSent is not derivable in ACA₀ either, if ACA₀ with \"N₀(M) is a well-order\" does not derive \"N(M) is a well-order\"; N(M) and N₀(M) are N and N₀ with the system M in place of the canonical codes (`covc_mnext_prv`, `mnext_of_arrow`, `msep_of`) [Lean; the hypothesis from the same quoted theorems, by hand; no second reader yet; N:cover-order].",
 "The converse foSent ⟹ covcSent is not derivable in ACA₀ either; ACA₀ derives none of covcSent, ntSent, KT(Σ) from foSent, swSent or moSent (`MSepG.msep`, `MSepG.msep_kt`), since ACA₀ with \"N₀(M) is a well-order\" does not derive \"N(M) is a well-order\" (`MSepG.mnext_not`); N(M) and N₀(M) are N and N₀ with the system M in place of the canonical codes (`covc_mnext_prv`, `mnext_of_arrow`) [Lean; no second reader yet; N:cover-order, N:separation-cover]. For ACA₀ with induction for all formulas this is not shown."),
(X,"larger than the case with one more symbol with two places [`msep_of` in `RoadWeakBaseCovOrdSen.lean`, from one hypothesis of the same kind as in the next point; no second reader yet].",
 "larger than the case with one more symbol with two places: ACA₀ derives neither the covering nor KT(Σ) from that case [`MSepG.msep`, `MSepG.msep_kt` in `RoadWeakBaseSepMSep.lean`; no theorem is quoted; no second reader yet]. For ACA₀ with induction for all formulas this is not shown."),
]
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
