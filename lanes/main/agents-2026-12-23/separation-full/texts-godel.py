"""Proposed texts (separation-full, first separation for ACA0 with induction for all formulas). To be applied only when RoadWeakBaseSepFGEnd is in the official build.
Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
X='lanes/main/weak-base/EXPOSITION.md'; K='lanes/main/agents-2026-12-23/kruskal-text/TEXT.md'
T=[
('ROADMAP-DETAILS.md',"[quoted; that it applies: by hand]. For ACA₀ with induction for all formulas the separation is not shown. The converse foSent",
 "[quoted; that it applies: by hand]. **ACA₀ with induction for all formulas** derives none of these implications either, nor gfSent, ndSent or codSent ⟹ moSent (`Gts.SepFG.full`): with transfinite induction along all canonical codes, for all formulas, it derives ndSent and not moSent (`Gts.SepFG.tco_mo`) [Lean; no second reader yet; N:separation-full]. The converse foSent"),
(X,"*Not shown:* the same for ACA₀ with induction for all formulas. The steps above do not carry over: there \"N is a well-order\" follows from \"N₀ is a well-order\" *(hand)*. Another way to step 4,",
 "The same holds for ACA₀ with induction for all formulas [`Gts.SepFG.full` in `RoadWeakBaseSepFGEnd.lean`]. The steps above do not carry over, since there \"N is a well-order\" follows from \"N₀ is a well-order\" *(hand)*. In their place: let T be this system with transfinite induction along the canonical codes for all formulas, also those with set variables. T derives that no sequence of canonical codes descends. The coded form of T has no derivation of the empty sequent if no sequence in M descends [`Gts.SepF.con_of_mo`, in RCA₀], and T does not derive the former, by Gödel's second theorem [`Gts.SepFG.tco_con`]. So T does not derive that no sequence in M descends [`Gts.SepFG.tco_mo`]. Another way to step 4 for ACA₀,"),
(K,"This says nothing about ACA₀ with induction for all formulas: whether that system derives (K₁) ⟹ (K₂) is not shown here. The argument with E does not carry over, since there \"E is a well-order\" follows from \"E₀ is a well-order\" [hand].",
 "**The same holds for ACA₀ with induction for all formulas** [Lean]. The argument with E does not carry over, since there \"E is a well-order\" follows from \"E₀ is a well-order\" [hand]. In its place, let Q be this system with transfinite induction along the tables for all formulas, also those with set variables, and let Q* be the coded sequent calculus with set variables and a rule for this induction.\n- Q derives that no sequence of tables descends, so it derives (K₁) [Lean].\n- RCA₀ derives: if no sequence in N₂ descends, then Q* has no derivation of the empty sequent [Lean]. The tables go into N₂ below one expression, with the order kept, and the notations of the derivations are taken above it.\n- By Gödel's second theorem, with its conditions proved in Lean for Q and Q*, Q does not derive that Q* has no derivation of the empty sequent [Lean]. So Q does not derive (K₂), and ACA₀ with induction for all formulas does not derive (K₁) ⟹ (K₂)."),
(K,"| ACA₀ does not derive (K₁) ⟹ (K₂) | `SepG.sep` | no |",
 "| ACA₀ does not derive (K₁) ⟹ (K₂) | `SepG.sep` | no |\n| nor does ACA₀ with induction for all formulas; Q derives \"no descent of tables\" and not \"no descent in N₂\" | `Gts.SepFG.full`, `Gts.SepFG.tco_mo` | no |\n| RCA₀: no descent in N₂ ⟹ Q* has no derivation of the empty sequent; Q does not derive this conclusion | `Gts.SepF.con_of_mo`, `Gts.SepFG.tco_con` | no |"),
(K,"- **The separation is for ACA₀** and the systems it contains, not for ACA₀ with induction for all formulas.",
 "- **The separation is for Q**, so for ACA₀ with induction for all formulas and the systems it contains. Π¹₁-CA₀ derives both cases; nothing is said about systems between Q and it."),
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
