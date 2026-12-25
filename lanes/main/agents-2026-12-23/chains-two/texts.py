"""Proposed texts (chains-two). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('lanes/main/agents-2026-12-23/patterns-text/TEXT.md',
 "For n = 2 we have an upper bound: Core(R₂⁺) ≤ |Π¹₃-CA₀| [hand, with Carlson 2009 and two theorems of Simpson's book as sources; no second reader; N:compensation]. With the outside theorem that is the type of the matrices with 4 rows, so it is ≤ κ₄; the conjecture asks for κ₃. For n ≥ 3 we have no upper bound.",
 "For n = 2 it does not reach more rows, and its type is at most κ₃: Core(R₂⁺) ≤ |Π¹₂-CA₀| [hand, with Carlson 2009 and theorems of Simpson's book as sources; no second reader; N:chains-two]. With section 3 and the outside theorem the core of R₂⁺ then has exactly the type of the matrices with 3 rows, |Π¹₂-CA₀|, and this is ≤ κ₃. For n ≥ 3 we have no upper bound."),
('lanes/main/agents-2026-12-23/patterns-text/TEXT.md',
 "The upper bound |Π¹₃-CA₀| for this core [hand; N:compensation] does not decide between them. We do not know which one fails; an expert should look at this first.",
 "We now have a proof by hand that this core has order type at most |Π¹₂-CA₀| [N:chains-two; no second reader]. With our lower bound [Lean] and the outside theorem on the matrices it has exactly that type. This agrees with the conjecture and with section 5, and not with the claim. It does not show an error in an argument, since none is printed; an expert should look at this first."),
('ROADMAP-DETAILS.md',
 "and it conflicts, by reading, with a claim of Wilken on n = 2 (N:novelty); the bound holds for every reading of",
 "and it conflicts, by reading, with a claim of Wilken on n = 2 (N:novelty); for n = 2 there is an upper bound by hand, |Π¹₂-CA₀|, so with the outside theorem this core has exactly the type of the matrices with 3 rows, which is one half of the compensation conjecture for n = 2 (N:chains-two, no second reader; in Lean: the core is bounded exactly by the chains of points in ≤₂, `RoadChainsTwo.core_two_lt_iff`); the bound from below holds for every reading of"),
]
bad=0; B={}
for f,a,b in T:
    B.setdefault(f,open(R+f).read())
    n=B[f].count(a)
    if n!=1: bad+=1; print('NOT ONCE',n,f,a[:60])
    B[f]=B[f].replace(a,b)
    if '--show' in sys.argv: print(f,'\nOLD',a,'\nNEW',b,'\n')
print('checked',len(T),'bad',bad)
if '--apply' in sys.argv and not bad:
    for f in B: open(R+f,'w').write(B[f])
