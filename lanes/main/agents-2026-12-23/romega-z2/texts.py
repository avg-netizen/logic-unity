"""Proposed texts (romega-z2). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/'
LOGTEXT="""25 December 2026, romega-z2 (lane D): the bound from below for all orders together, up to the ordinal of Z₂. In our library, from plain definitions (`RoadRomegaPlain`, `Romega.romega`): all standard Bashicu matrices together have a smaller order type than the core of R_ω, with and without addition; they embed in the core below one point. In the sandbox, with Goucher's theorem compiled next to our library (`RomegaZ2.lean`): |Z₂| ≤ sup of the types of the cores of Rₙ⁺, |Z₂| < type of the core of R_ω⁺ and of R_ω, |Z₂| ≤ sup κ_N; and Z₂ with all true Σ¹₁ sentences proves of no arithmetical relation that contains all the cores of Rₙ⁺ that it is well-founded. The converse (sup ≤ |Z₂|) is open. Note: lanes/main/agents-2026-12-23/romega-z2/NOTE.md."""
T=[
('patterns-text/TEXT.md',"For the supremum, step 3 is `Z2BM4.z2_eq_bm4` in github.com/apgoucher/z2_eq_bm4, commit 9bd7bb0. Steps 2 to 4 are not in our Lean.",
"""For the supremum, step 3 is `Z2BM4.z2_eq_bm4` in github.com/apgoucher/z2_eq_bm4, commit 9bd7bb0. Steps 2 to 4 are not in our Lean library.

**All orders together.** For the supremum, steps 1 to 3 are now one theorem that Lean checks from end to end, in a separate place where that project (commit fd800ecc) is compiled next to our library [outside for step 3; steps 1 and 2 are ours; N:romega-z2]. Let |Z₂| be the ordinal defined there. Then:

- |Z₂| ≤ sup κ_N;
- |Z₂| ≤ the supremum over n of the order types of the cores of R_n⁺;
- |Z₂| is *smaller* than the order type of the core of R_ω, with and without addition.

The third point is strict for a simple reason [Lean, in our library: `Romega.romega`]. The core of R_ω, where a copy has to keep all the relations ≤₁, ≤₂, …, has points x < y < z with x ≤ₖ y ≤ₖ z for all k. The points x, y realize (0,…,0)(1,…,1) with any number of rows, so z is above the values of all standard matrices (with addition, already y is). If each finite set is compared for finitely many relations only, we have "at least", not "larger". The converse, that the cores of the R_n⁺ all have types below |Z₂|, is known for n ≤ 2 only.

*What this says about proofs* [the same place]. Take any arithmetical relation on the numbers into which the cores of all R_n⁺ can be mapped with their order, for example a common notation system for them. Then Z₂ does not prove that it is well-founded, not even with all true Σ¹₁ sentences as further axioms."""),
('patterns-text/TEXT.md','[source; the subscript is not legible in our scan]. The core is the set of ordinals that occur in least copies. That paper has addition in the language. For the pure structure, section 5 gives the direction "at least".',
 '[source, p. 63; R_ω is defined just before, by α ≤ₙ β iff R_ω|α is a Σₙ-elementary substructure of R_ω|β, for all n ∈ ω]. The core is the set of ordinals that occur in least copies; for R_ω it is not defined separately on that page. That paper has addition in the language. Section 5 gives the direction "at least", with and without addition, in Lean except for reading the definitions. It also shows that the whole core of R_ω is longer than that ordinal, if copies have to keep all relations; so a notation system for exactly this ordinal can then use only a part of the core.'),
('patterns-text/TEXT.md',"| κ_N ≥ \\|Π¹_{N−1}-CA₀\\|, sup κ_N ≥ \\|Z₂\\| | none | citation, section 5 |",
 "| All standard matrices, with any number of rows: shorter than the core of R_ω, with and without addition | `Romega.romega` | Lean, from plain definitions |\n| sup κ_N ≥ \\|Z₂\\|; the same for the cores of R_n⁺; core of R_ω > \\|Z₂\\| | `QiOutside.z2_le_values`, `z2_le_orders`, `z2_lt_romega` | Lean together with the outside project, section 5 |\n| κ_N ≥ \\|Π¹_{N−1}-CA₀\\| for single N | none | citation, section 5 |"),
('additive-text/TEXT.md',"In 2001 he wrote that he expects the core of R_ω, with all ≤ₙ, to yield the ordinal of full second order arithmetic.",
 "In 2001 he wrote that he expects the core of R_ω, with all ≤ₙ, to yield the ordinal of full second order arithmetic. One direction of this is now checked by Lean, together with Goucher's project: |Z₂| is at most the supremum of the types of the cores of the R_n⁺, and smaller than the type of the core of R_ω⁺ if copies have to keep all the relations [outside for the matrices and Z₂, Lean for the rest; N:romega-z2]. The other direction is open for n ≥ 3 (section 8.3)."),
]
bad=0; B={}
for f,a,b in T:
    B.setdefault(f,open(R+f).read())
    n=B[f].count(a)
    if n!=1: bad+=1; print('NOT ONCE',n,f,a[:60])
    B[f]=B[f].replace(a,b)
    if '--show' in sys.argv: print(f,'\nOLD',a,'\nNEW',b,'\n')
if '--show' in sys.argv: print(LOGTEXT)
print('checked',len(T),'bad',bad)
if '--apply' in sys.argv and not bad:
    for f in B: open(R+f,'w').write(B[f])
