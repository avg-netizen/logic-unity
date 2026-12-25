"""Proposed texts (read-chains-two). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
Contains the page texts of ../chains-two/texts.py with the state after the second reading: apply this file INSTEAD of that one."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C='lanes/main/agents-2026-12-23/chains-two/NOTE.md'
P='lanes/main/agents-2026-12-23/patterns-text/TEXT.md'
LOGTEXT="""25 December 2026, read-chains-two (lane D): second reading of the hand proof of Core(R₂⁺) ≤ |Π¹₂-CA₀| (chains-two, section 2; compensation, section 3). It holds with one repair: law (C) must be asked at good points only, else some free extensions are no models. Fact 0 and the equality of the cores for Carlson's variant and the elementary relations are in print (arXiv 1104.1686, Lemma 0.4, Corollaries 0.8, 0.9). Note: lanes/main/agents-2026-12-23/read-chains-two/NOTE.md."""
T={
'note':[
(C,"- The proof in section 2 is by hand and has no second reader. It uses",
   "- The proof in section 2 is by hand. Second reading, 25 December: it holds, with a repair to law (C) (`../read-chains-two/NOTE.md`). It uses"),
(C,"That it is the core of the elementary relations, which our Lean has, is his remark (\"The equivalence of the two definitions will be established elsewhere\", before 5.3). Lane A's bound rests on it, too. I did not prove it.",
   "That it is isomorphic to the core of the elementary relations, which our Lean has, is in print: Carlson, *Categoricity for patterns of order 2*, arXiv 1104.1686, Corollaries 0.8 and 0.9. Lane A's bound rests on it, too."),
(C,"- (C) if x ⊑ₖ y for cofinally many y below a limit a, then x ⊑ₖ a.",
   "- (C) if a is good (see below) and x ⊑ₖ y for cofinally many y < a, then x ⊑ₖ a. (Corrected 25 December. The first version asked this for all limits a; then C(Q/N) can fail to be a model, `../read-chains-two/NOTE.md`, section 2.)"),
(C,"*Proof.* 14.8 (3) with N in place of R₂. ∎",
   "*Proof.* 14.8 (3) with N in place of R₂; in print as Lemmas 0.4 and 0.6 (3\\*) of Carlson, arXiv 1104.1686. ∎"),
(C,"- (U) for a ⊏₂ b, a and b new: if a set W was put below a after stage m, copy it",
   "- (U) for a ⊏₂ b, a and b new: if a was there at stage m and a set W was put below a after stage m, copy it"),
(C,"- Carlson's variant of the relations against the elementary ones on the core (weak point 2).\n",""),
],
'pages':[
(P,"For n = 2 we have an upper bound: Core(R₂⁺) ≤ |Π¹₃-CA₀| [hand, with Carlson 2009 and two theorems of Simpson's book as sources; no second reader; N:compensation]. With the outside theorem that is the type of the matrices with 4 rows, so it is ≤ κ₄; the conjecture asks for κ₃. For n ≥ 3 we have no upper bound.",
 "For n = 2 it does not reach more rows, and its type is at most κ₃: Core(R₂⁺) ≤ |Π¹₂-CA₀| [hand, read twice, with Carlson 2009 and theorems of Simpson's book as sources; N:chains-two, N:read-chains-two]. With section 3 and the outside theorem the core of R₂⁺ then has exactly the type of the matrices with 3 rows, |Π¹₂-CA₀|, and this is ≤ κ₃. For n ≥ 3 we have no upper bound."),
(P,"The upper bound |Π¹₃-CA₀| for this core [hand; N:compensation] does not decide between them. We do not know which one fails; an expert should look at this first.",
 "We now have a proof by hand that this core has order type at most |Π¹₂-CA₀| [N:chains-two; second reading N:read-chains-two]. With our lower bound [Lean] and the outside theorem on the matrices it has exactly that type. This agrees with the conjecture and with section 5, and not with the claim. It does not show an error in an argument, since none is printed; an expert should look at this first."),
('ROADMAP-DETAILS.md',
 "and it conflicts, by reading, with a claim of Wilken on n = 2 (N:novelty); the bound holds for every reading of",
 "and it conflicts, by reading, with a claim of Wilken on n = 2 (N:novelty); for n = 2 there is an upper bound by hand, |Π¹₂-CA₀|, so with the outside theorem this core has exactly the type of the matrices with 3 rows, which is one half of the compensation conjecture for n = 2 (N:chains-two, second reading N:read-chains-two; in Lean: the core is bounded exactly by the chains of points in ≤₂, `RoadChainsTwo.core_two_lt_iff`); the bound from below holds for every reading of"),
],
}
bad=0; B={}; n0=0
for key,L in T.items():
    for f,a,b in L:
        B.setdefault(f,open(R+f).read()); n0+=1
        n=B[f].count(a)
        if n!=1: bad+=1; print('NOT ONCE',n,key,f,a[:60])
        B[f]=B[f].replace(a,b)
        if '--show' in sys.argv: print(key,f,'\nOLD',a,'\nNEW',b,'\n')
if '--show' in sys.argv: print(LOGTEXT)
print('checked',n0,'bad',bad)
if '--apply' in sys.argv and not bad:
    for f in B: open(R+f,'w').write(B[f])
