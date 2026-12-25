"""Proposed texts (kt-order, after the ports). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
All separations here start from the WELL-ORDER of M_Γ or of F, not from ntSent or fuSent. The log paragraph is LOGTEXT; --apply does not write it."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'; A='lanes/main/agents-2026-12-23/'
T=[
('ROADMAP.md',"nor from the covering of the canonical codes (`Gts.SepKG.full_covc'`) [Lean, no second reader yet; N:nt-order, N:cover-upper];",
 "nor from the covering of the canonical codes (`Gts.SepKG.full_covc'`) [Lean, no second reader yet; N:nt-order, N:cover-upper]; above it: ACA₀ with induction for all formulas does not derive the case of all terms over c, g, h, k, f from the well-order of M_Γ (`Gts.OrdAG.full`), nor KT(Σ) from the well-order of a longer system F that belongs to that case (`Gts.OrdBG.full`) [Lean, no second reader yet; N:kt-order]; whether these follow from the cases of Kruskal's theorem in place of the well-orders is open;"),
('ROADMAP-DETAILS.md',"the separations themselves are not carried out [hand, tested by program; not in Lean, no second reader yet; N:nt-order, N:fu-order].",
 "the separations from the sentences are not carried out [hand, tested by program; not in Lean, no second reader yet; N:nt-order, N:fu-order]."),
('ROADMAP-DETAILS.md',"and that KT(Σ) implies the same for the third system (K) without three of its members (`kt_kk_prv`) [Lean, no second reader yet; N:kt-order].",
 "and that KT(Σ) implies the same for the third system (K) without three of its members (`kt_kk_prv`). So, starting from the well-orders and not from the sentences: ACA₀ with induction for all formulas derives neither the case of all these terms nor KT(Σ) from the well-order of the first system, M_Γ (`Gts.OrdAG.full`), and it does not derive KT(Σ) from the well-order of F (`Gts.OrdBG.full`) [Lean, no second reader yet; N:kt-order]. To start from the sentences one needs that the well-order of M_Γ implies `ntSent` and that of F implies the case of all these terms; both are by hand only."),
('lanes/main/weak-base/EXPOSITION.md',"In Lean: KT(Σ) implies that K without three of its members has no descending sequence, `kt_kk_prv`; N:kt-order] |",
 "In Lean: KT(Σ) implies that K without three of its members has no descending sequence, `kt_kk_prv`; N:kt-order]. ACA₀ with induction for all formulas does not derive KT(Σ) from the well-order of M_Γ, nor from that of a system F between M_Γ and K [`Gts.OrdAG.full`, `Gts.OrdBG.full`; no second reader yet]. Whether it derives KT(Σ) from the covering for recognized tapes is open |"),
(A+'day-summary/SUMMARY.md',"what concerns the covering of the canonical codes: 22:18.**","what concerns the covering of the canonical codes: 22:18; the last two rows of the table in point 7: 22:25.**"),
(A+'day-summary/SUMMARY.md',"Two pieces of work are unfinished (list at the end of the next section); `cover-upper` was finished at 22:17 and `finite-tapes-h` at 22:18.",
 "What is unfinished stands at the end of the next section; `cover-upper` was finished at 22:17, `finite-tapes-h` at 22:18 and `kt-order` at 22:25."),
(A+'day-summary/SUMMARY.md',"| Kruskal's theorem, all terms over c, g, h, k, f | F | Lean (`fu_ft_prv`) | by hand | open |",
 "| Kruskal's theorem, all terms over c, g, h, k, f | F | Lean (`fu_ft_prv`) | by hand | open; from the well-order of M_Γ: Lean (`Gts.OrdAG.full`) |"),
(A+'day-summary/SUMMARY.md',"| K | Lean (`kt_kk_prv`) | by hand | open |","| K | Lean (`kt_kk_prv`) | by hand | open; from the well-order of F: Lean (`Gts.OrdBG.full`) |"),
(A+'day-summary/SUMMARY.md',"That F is longer than M_Γ, and K longer than F, is by hand as well. No row has a second reader. Notes: N:cover-order, N:cover-upper, N:nt-order, N:fu-order.",
 "All of M_Γ lies below one member of F, and all of F below one member of K (`mg_kapF`, `ft_kapK`) [Lean]. In the last row the Lean results are about K without three of its members. In the last two rows the separation starts from the well-order of the system before, not from the statement before; the two would be the same if the \"by hand\" above it were in Lean. No row has a second reader. Notes: N:cover-order, N:cover-upper, N:nt-order, N:fu-order, N:kt-order."),
(A+'day-summary/SUMMARY.md',"| `kt-order` | The last two rows in point 7 | The ⟹ is in Lean for both. That ACA₀ does not derive one row from the row before is not carried out |\n",""),
(A+'day-summary/SUMMARY.md',"| | covering of the canonical codes ↔ well-order of M_ℓ |",
 "| | nor the case of all terms over c, g, h, k, f from the well-order of M_Γ, nor KT(Σ) from the well-order of F | `Gts.OrdAG.full`, `Gts.OrdBG.full` | ours | no | none |\n| | case of all terms over c, g, h, k, f → well-order of F; KT(Σ) → well-order of K without three members | `Uni.fu_ft_prv`, `Uni.kt_kk_prv` | ours | no | none |\n| | covering of the canonical codes ↔ well-order of M_ℓ |"),
(A+'handover/LEAN-QUEUE.md',"5. **The two highest separations** (`kt-order/NOTE.md`): module `Top` and the two ports, 21 modules written by scripts.",
 "5. **The two highest separations: done**, 24 December, 22:25 (1da1043, fef2b01, e6750b9; claim `kt-order`), from the well-orders of M_Γ and F, not from the sentences. `Gts.OrdAG.full`, `Gts.OrdBG.full` are built on the main machine; axioms propext, Classical.choice, Quot.sound."),
]
LOGTEXT="""**kt-order** (24 December 2026, Claude Opus 5.6; components 5 and 8) [Lean, no second reader yet; N:kt-order]. RCA₀ derives fuSent ⟹ "no sequence in F descends" (`Uni.fu_ft_prv`) and ktSent ⟹ "no sequence in K descends", K without three of its members (`Uni.kt_kk_prv`). All of M_Γ lies below one member of F, all of F below one member of K (`Fto.mg_kapF`, `Fto.ft_kapK`). **From the well-orders, not from the sentences:** ACA₀ with induction for all formulas derives neither `fuSent` nor `ktSent` from the well-order of M_Γ (`Gts.OrdAG.full`), and does not derive `ktSent` from that of F (`Gts.OrdBG.full`). Open in Lean: ntSent ⟹ fuSent and fuSent ⟹ ktSent; needed for a separation there: the well-orders of M_Γ and F imply `ntSent` and `fuSent`, which is by hand only."""
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
