"""Proposed texts (gamma-upper). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
To be applied after the texts of `../fu-upper/texts.py`."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
A='lanes/main/agents-2026-12-23/'
X='lanes/main/weak-base/EXPOSITION.md'
D=A+'day-summary/SUMMARY.md'
N=A+'nt-order/NOTE.md'
P=A+'nt-order/PROOF.md'
K=A+'kt-order/NOTE.md'
DT='ROADMAP-DETAILS.md'
T=[
('ROADMAP.md',"this case gives over RCA₀ the well-order of a system M_Γ (`nt_mg`), and ACA₀",
 "this case is equivalent over RCA₀ to the well-order of a system M_Γ (`nt_iff_mg`) [Lean, no second reader yet; N:gamma-upper], and ACA₀"),
('ROADMAP.md',"whether that covering gives the case of all these terms is open;",
 "nor does it derive the case of all these terms from that covering (`Gts.OrdAG.full_cov'`) [Lean, no second reader yet; N:gamma-upper];"),
(DT,"Open in Lean: whether the principle implies the case of all these terms in another way. By hand it is expected that ACA₀ with induction for all formulas does not derive this: the three sentences are equivalent to the well-orders of three systems of the same notations, and all of the shorter one lies below one member of the longer one [hand, tested by program; no second reader yet; N:nt-order, N:fu-order].",
 "Nor does the principle imply the case of all these terms in another way: ACA₀ with induction for all formulas derives `fuSent` neither from it nor from `ntSent` (`Gts.OrdAG.full_cov'`, `full_nt'`) [Lean, no hypothesis; no second reader yet; N:gamma-upper]. The reason: the sentences belong to the well-orders of systems of the same notations, and all of the shorter one lies below one member of the longer one."),
(DT,"To start from `ntSent` one needs that the well-order of M_Γ implies it.",
 "RCA₀ derives also that the well-order of M_Γ implies `ntSent` (`mg_nt`), which gives the separation of `fuSent` from `ntSent` above."),
(DT,"The converse mgSent ⟹ ntSent is by hand [hand, tested by program; not in Lean, no second reader yet; N:nt-order].",
 "RCA₀ derives the converse mgSent ⟹ ntSent too (`mg_nt`), so `ntSent`, the covering principle for all recognized tapes and mgSent are equivalent over RCA₀ (`nt_iff_mg`, `cov_iff_mg`) [Lean, no second reader yet; N:gamma-upper; proof on paper in N:nt-order]."),
(X,"[covering ⟹ well-order in Lean; the converse by hand and tested by program, not in Lean; no second reader yet; N:nt-order]","[no second reader yet; N:nt-order, N:gamma-upper]"),
(X,"| no | no | yes | `cov_nt_prv`; `nt_mg`: a lower bound |","| no | no | yes | `cov_nt_prv`, `cov_iff_mg` |"),
(X,"Whether this principle implies KT(Σ) is open. For the covering","RCA₀ derives that this principle is equivalent to the well-order of a system of notations, M_Γ [`cov_iff_mg` in `RoadWeakBaseGamUpFin.lean`; no second reader yet]. ACA₀ with induction for all formulas derives from it neither Kruskal's theorem for all terms over these symbols nor KT(Σ) [`Gts.OrdAG.full_cov'` in the same module; no second reader yet]. For the covering"),
(D,"| covering of all recognized tapes | M_Γ | Lean (`nt_mg`) | by hand |","| covering of all recognized tapes | M_Γ | Lean (`nt_mg`) | Lean (`mg_nt`) |"),
(D,"| open; from the well-order of M_Γ: Lean (`Gts.OrdAG.full`) |","| Lean (`Gts.OrdAG.full_cov'`) |"),
(D," In the last row but one the separation starts from the well-order of the system before, not from the statement before; the two would be the same if the \"by hand\" above it were in Lean.",""),
(D,"N:nt-order, N:fu-order, N:kt-order, N:fu-upper.","N:nt-order, N:gamma-upper, N:fu-order, N:kt-order, N:fu-upper."),
(D,"| | nor the case of all terms over c, g, h, k, f from the well-order of M_Γ, nor KT(Σ) from the well-order of F | `Gts.OrdAG.full`, `Gts.OrdBG.full` |",
 "| | nor the case of all terms over c, g, h, k, f from the covering of all recognized tapes, nor KT(Σ) from the well-order of F | `Gts.OrdAG.full_cov'`, `Gts.OrdBG.full` |"),
(D,"| | covering of all recognized tapes → well-order of M_Γ | `Uni.nt_mg` |","| | covering of all recognized tapes ↔ well-order of M_Γ | `Uni.cov_iff_mg` |"),
(N,"2. **mgSent ⟹ ntSent is by hand**, tested by program. So \"exactly M_Γ\" is Lean from one side only.","2. **mgSent ⟹ ntSent: settled since**, in Lean (`Uni.mg_nt`, `Uni.nt_iff_mg`, N:gamma-upper)."),
(N,"| mgSent ⟹ ntSent | by hand; program |","| mgSent ⟹ ntSent: `Uni.mg_nt` (N:gamma-upper) | Lean |"),
(N,"| mgSent ⟹ ntSent | by hand, not in Lean | `PROOF.md` |","| mgSent ⟹ ntSent | RCA₀ derives it | `Uni.mg_nt` (N:gamma-upper) |"),
(N,"| **ntSent ⟹ fuSent; fuSent ⟹ ktSent; ntSent ⟹ ktSent** | **open** | only for a direct way: if covSent holds, no function maps all terms to those of `ntSent` with embeddings reflected (`Uni.nomap_prv`) |",
 "| ntSent ⟹ fuSent; ntSent ⟹ ktSent; fuSent ⟹ ktSent | ACA₀ with full induction derives none of them | `Gts.OrdAG.full_nt'` (N:gamma-upper), `Gts.OrdBG.full_fu` (N:fu-upper) |"),
(N,"2. mgSent ⟹ ntSent in Lean, after `PROOF.md`, sections 3 and 4.","2. Done: mgSent ⟹ ntSent in Lean (N:gamma-upper)."),
(P,"The direction ⟸ is by hand, tested by program (`scratch/sys_g.py`, `upper_g.py`).","The direction ⟸ too (`Uni.mg_nt`, N:gamma-upper); before that it was tested by program (`scratch/sys_g.py`, `upper_g.py`)."),
(P,"## 3. The labels are ranked below Γ [by hand]","## 3. The labels are ranked below Γ [Lean `Gup.Rk.theLS`]"),
(P,"## 4. No descent in M_Γ ⟹ ntSent [by hand]","## 4. No descent in M_Γ ⟹ ntSent [Lean `Uni.mg_nt`]"),
(K,"ntSent ⟹ fuSent and fuSent ⟹ ktSent stay open in Lean.","Both are settled since: ntSent ⟹ fuSent by `Gts.OrdAG.full_nt'` (N:gamma-upper), fuSent ⟹ ktSent by `Gts.OrdBG.full_fu` (N:fu-upper); neither is derivable."),
]
# The texts of fu-upper come first. If they are not applied yet, the check applies them in memory; --apply then refuses.
F={'__name__':'x'}; src=open(R+A+'fu-upper/texts.py').read(); exec(src[src.index('import sys'):src.index('LOGTEXT=')],F)
bad=0; B={}; first=0
for f,a,b in F['T']:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)==1 and b not in t: first+=1; B[f]=t.replace(a,b)
if first: print(first,'texts of fu-upper are not applied yet (applied in memory for this check)')
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad and not first:
    for f,t in B.items(): open(R+f,'w').write(t)
