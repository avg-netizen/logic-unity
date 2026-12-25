"""Proposed texts (fu-upper-lean). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
The log paragraph is LOGTEXT; --apply does not write it. What rests on gamma-upper (mgSent => ntSent) is left as it stands."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'; A='lanes/main/agents-2026-12-23/'
S=A+'day-summary/SUMMARY.md'; DT='ROADMAP-DETAILS.md'; EX='lanes/main/weak-base/EXPOSITION.md'
T=[
('ROADMAP.md',"[Lean, no second reader yet; N:kt-order]; whether these follow from the cases of Kruskal's theorem in place of the well-orders is open;",
 "[Lean, no second reader yet; N:kt-order]; the case of all these terms is equivalent over RCA₀ to the well-order of F (`fu_iff_ft`), so ACA₀ with induction for all formulas does not derive KT(Σ) from this case either, nor from the covering of all recognized tapes (`Gts.OrdBG.full_fu`, `full_cov`) [Lean, no second reader yet; N:fu-upper]; whether that covering gives the case of all these terms is open;"),
(DT,"Open: whether the principle implies the case of all these terms, or KT(Σ), in another way. By hand it is expected that ACA₀ with induction for all formulas derives neither, nor KT(Σ) from the case of all these terms: the three sentences are equivalent to the well-orders of three systems of the same notations, and all of the shorter one lies below one member of the longer one; the separations from the sentences are not carried out [hand, tested by program; not in Lean, no second reader yet; N:nt-order, N:fu-order].",
 "**KT(Σ) does not follow:** ACA₀ with induction for all formulas derives KT(Σ) neither from the principle nor from `ntSent` (`Gts.OrdBG.full_cov`), nor from the case of all these terms, `fuSent` (`Gts.OrdBG.full_fu`) [Lean, no hypothesis; no second reader yet; N:fu-upper]. Open in Lean: whether the principle implies the case of all these terms in another way. By hand it is expected that ACA₀ with induction for all formulas does not derive this: the three sentences are equivalent to the well-orders of three systems of the same notations, and all of the shorter one lies below one member of the longer one [hand, tested by program; no second reader yet; N:nt-order, N:fu-order]."),
(DT,"In Lean is one direction for each: RCA₀ derives that Kruskal's theorem for all these terms implies that no sequence in the second system (F) descends (`fu_ft_prv`), and that KT(Σ) implies the same for the third system (K) without three of its members (`kt_kk_prv`).",
 "RCA₀ derives that Kruskal's theorem for all these terms is equivalent to \"no sequence in the second system (F) descends\" (`fu_iff_ft`; the directions: `fu_ft_prv`, `ft_fu`) [Lean, no second reader yet; N:kt-order, N:fu-upper], and that KT(Σ) implies the same for the third system (K) without three of its members (`kt_kk_prv`); the converse for K is by hand."),
(DT,"To start from the sentences one needs that the well-order of M_Γ implies `ntSent` and that of F implies the case of all these terms; both are by hand only.",
 "For F the sentence and the well-order are equivalent, which gives the separation of KT(Σ) from `fuSent` above. To start from `ntSent` one needs that the well-order of M_Γ implies it."),
(EX,"Whether it derives KT(Σ) from the covering for recognized tapes is open |",
 "It does not derive KT(Σ) from the covering for recognized tapes either, nor from Kruskal's theorem for all terms over c, g, h, k, f, which is equivalent over RCA₀ to the well-order of F [`Gts.OrdBG.full_cov`, `Gts.OrdBG.full_fu`, `fu_iff_ft`; no second reader yet; N:fu-upper] |"),
(S,"| Kruskal's theorem, all terms over c, g, h, k, f | F | Lean (`fu_ft_prv`) | by hand |","| Kruskal's theorem, all terms over c, g, h, k, f | F | Lean (`fu_ft_prv`) | Lean (`ft_fu`) |"),
(S,"| K | Lean (`kt_kk_prv`) | by hand | open; from the well-order of F: Lean (`Gts.OrdBG.full`) |","| K | Lean (`kt_kk_prv`) | by hand | Lean (`Gts.OrdBG.full_fu`) |"),
(S,"In the last two rows the separation starts from the well-order of the system before, not from the statement before; the two would be the same if the \"by hand\" above it were in Lean.",
 "KT(Σ) does not follow from the covering of all recognized tapes either (`Gts.OrdBG.full_cov`) [Lean]. In the last row but one the separation starts from the well-order of the system before, not from the statement before; the two would be the same if the \"by hand\" above it were in Lean."),
(S,"N:cover-order, N:cover-upper, N:nt-order, N:fu-order, N:kt-order.\n8.","N:cover-order, N:cover-upper, N:nt-order, N:fu-order, N:kt-order, N:fu-upper.\n8."),
(S,"| | case of all terms over c, g, h, k, f → well-order of F; KT(Σ) → well-order of K without three members | `Uni.fu_ft_prv`, `Uni.kt_kk_prv` | ours | no | none |",
 "| | nor KT(Σ) from the case of all terms over c, g, h, k, f, or from the covering of all recognized tapes | `Gts.OrdBG.full_fu`, `Gts.OrdBG.full_cov` | ours | no | none |\n| | case of all terms over c, g, h, k, f ↔ well-order of F; KT(Σ) → well-order of K without three members | `Uni.fu_iff_ft`, `Uni.kt_kk_prv` | ours | no | none |"),
]
LOGTEXT="""**fu-upper, fu-upper-lean** (24 December 2026, Claude Opus 5.6; components 5 and 8) [Lean, no second reader yet; N:fu-upper]. RCA₀ derives that Kruskal's theorem for all terms over c, g, h, k, f is equivalent to "no sequence in F descends" (`Uni.fu_iff_ft`; new is the direction from F, `Uni.ft_fu`). So the separation of KT(Σ) now starts from sentences on embedding and not from a well-order: ACA₀ with induction for all formulas derives neither `ktSent` nor `kkSent` from `fuSent` (`Gts.OrdBG.full_fu`), and neither from `covSent`, the covering of all recognized tapes, or `ntSent` (`Gts.OrdBG.full_cov`). Modules `RoadWeakBaseFuUpName`, `FuUpVal`, `FuUpSen`, `FuUpSep`. Open in Lean: that `fuSent` does not follow from `ntSent` (needs mgSent ⟹ ntSent, `gamma-upper`), and the converse for K."""
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
