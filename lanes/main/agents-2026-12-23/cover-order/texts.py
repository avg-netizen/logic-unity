"""Proposed texts (cover-order). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
X='lanes/main/weak-base/EXPOSITION.md'
T=[
('ROADMAP.md',"for the canonical codes alone the exact case is open, between `ntSent` and `foSent`, all terms over c, g, h, f (`covc_fo_prv`);",
 "for the canonical codes alone the covering is equivalent over RCA₀ to the well-order of a system M_ℓ of notations [hand, tested by program; not in Lean, no second reader yet; N:cover-order]; it gives Kruskal's theorem `foSent` for all terms over c, g, h, f (`covc_fo_prv`), and ACA₀ does not derive the converse [Lean, from one hypothesis: `msep_of`; the hypothesis from quoted theorems, as below; no second reader yet; N:cover-order];"),
('ROADMAP-DETAILS.md',"The converses swSent ⟹ covcSent and covcSent ⟹ ntSent are open. The exact case is open: in canonical tapes",
 "The converse foSent ⟹ covcSent is not derivable in ACA₀ either, if ACA₀ with \"N₀(M) is a well-order\" does not derive \"N(M) is a well-order\"; N(M) and N₀(M) are N and N₀ with the system M in place of the canonical codes (`covc_mnext_prv`, `mnext_of_arrow`, `msep_of`) [Lean; the hypothesis from the same quoted theorems, by hand; no second reader yet; N:cover-order]. covcSent is equivalent over RCA₀ to \"no sequence in M_ℓ descends\": M_ℓ is M with the expressions ⟨2;0,q;s⟩, q ≤ ℓ, where ℓ is the expression that stands for φ(ω,0) [hand, tested by program; not in Lean, no second reader yet; N:cover-order]. The converse covcSent ⟹ ntSent is open. No case of Kruskal's theorem with finitely many symbols is known that is equivalent to covcSent: in canonical tapes"),
(X,"| Covering for canonical tapes | open | no | no | yes | `covc_mnext_prv`: a lower bound |",
 "| Covering for canonical tapes | a system M_ℓ, longer than M [by hand and tested by program, not in Lean; N:cover-order] | no | no | yes | `covc_mnext_prv`: a lower bound |"),
(X,"The exact case for them is open; it is larger than the case for the well-order (next point).",
 "For the covering itself no such class of terms with finitely many symbols is known. It is larger than the case for the well-order (next point), and by the same argument larger than the case with one more symbol with two places [`msep_of` in `RoadWeakBaseCovOrdSen.lean`, from one hypothesis of the same kind as in the next point; no second reader yet]. By hand, and tested by program, it is equivalent over RCA₀ to the well-order of a somewhat longer system of notations [N:cover-order; not in Lean, no second reader yet]."),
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
