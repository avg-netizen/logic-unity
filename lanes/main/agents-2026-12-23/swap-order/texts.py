"""Proposed texts (swap-order). Default: checks that each old text occurs exactly once. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
X='lanes/main/weak-base/EXPOSITION.md'
T=[
('ROADMAP.md',"for the canonical codes alone the exact case is open, between `ntSent` and `swSent` (`covc_sw_between`, no second reader yet);",
 "for the canonical codes alone the exact case is open, between `ntSent` and `foSent`, all terms over c, g, h, f (`covc_fo_prv`); over RCA₀ `foSent`, `swSent` and the well-order of a system M of notations are equivalent (`fo_mo_iff_prv`, `sw_mo_iff_prv`) [Lean, no second reader yet; N:swap-order];"),
('ROADMAP-DETAILS.md',"RCA₀ derives covcSent ⟹ swSent ⟹ gfSent (`covc_sw_between`, `sw_std`) [Lean; N:kruskal-swap, no second reader yet].",
 "RCA₀ derives covcSent ⟹ swSent ⟹ gfSent (`covc_sw_between`, `sw_std`) [Lean; N:kruskal-swap, no second reader yet]. The exchange changes nothing: RCA₀ derives foSent ⟺ swSent ⟺ moSent, where foSent has the same terms with the usual embedding, and moSent says that no sequence descends in the system M: the expressions of the canonical codes with their comparator, stages 0, 1, 2 only, first part 0 at stage 1, first two parts 0 at stage 2, exponents 0, and stages that may also go down from outside to inside (`fo_mo_iff_prv`, `sw_mo_iff_prv`, `fo_sw_iff_prv`) [Lean; proof on paper in N:swap-order; no second reader yet]. So covcSent ⟹ foSent (`covc_fo_prv`)."),
(X,"The same holds with one more symbol with two places, if the embedding may exchange these places [`covc_sw_prv` in `RoadWeakBaseKswSen.lean`; no second reader yet].",
 "The same holds with one more symbol with two places [`covc_fo_prv` in `RoadWeakBaseSwapOrdSen.lean`]. This larger case is equivalent to the same case with an embedding that may exchange these two places, and to the well-order of a system of notations that uses the comparator of the canonical codes on more expressions [`fo_sw_iff_prv`, `fo_mo_iff_prv`; no second reader yet]."),
]
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
