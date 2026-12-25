"""Proposed texts (cover-lower). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
X='lanes/main/weak-base/EXPOSITION.md'
T=[
('ROADMAP.md',"for the canonical codes alone the covering is equivalent over RCA₀ to the well-order of a system M_ℓ of notations [hand, tested by program; not in Lean, no second reader yet; N:cover-order];",
 "for the canonical codes alone the covering gives over RCA₀ the well-order of a system M_ℓ of notations (`covc_ml`) [Lean, no second reader yet; N:cover-lower]; the converse is proved [hand, tested by program; not in Lean, no second reader yet; N:cover-order];"),
('ROADMAP-DETAILS.md',"covcSent is equivalent over RCA₀ to \"no sequence in M_ℓ descends\": M_ℓ is M with the expressions ⟨2;0,q;s⟩, q ≤ ℓ, where ℓ is the expression that stands for φ(ω,0) [hand, tested by program; not in Lean, no second reader yet; N:cover-order].",
 "RCA₀ derives covcSent ⟹ mlSent, \"no sequence in M_ℓ descends\" (`covc_ml`; also ntSent ⟹ mlSent, `nt_ml`): M_ℓ is M with the expressions ⟨2;0,q;s⟩, q ≤ ℓ, where ℓ is the expression that stands for φ(ω,0) [Lean, no second reader yet; N:cover-lower]. The converse mlSent ⟹ covcSent, so that the two are equivalent over RCA₀, is by hand [hand, tested by program; not in Lean, no second reader yet; N:cover-order]."),
(X,"| a system M_ℓ, longer than M [by hand and tested by program, not in Lean; N:cover-order] | no | no | yes | `covc_mnext_prv`: a lower bound |",
 "| a system M_ℓ, longer than M [covering ⟹ well-order in Lean, N:cover-lower; the converse by hand and tested by program, not in Lean, N:cover-order] | no | no | yes | `covc_ml`: a lower bound |"),
(X,"By hand, and tested by program, it is equivalent over RCA₀ to the well-order of a somewhat longer system of notations [N:cover-order; not in Lean, no second reader yet].",
 "RCA₀ derives from it the well-order of a somewhat longer system of notations [`covc_ml` in `RoadWeakBaseCovLowMap.lean`; no second reader yet]. The converse, and so the equivalence, is proved by hand and tested by program [N:cover-order; not in Lean, no second reader yet]."),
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
