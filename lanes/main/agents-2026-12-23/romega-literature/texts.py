"""Proposed texts (romega-literature). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/'
T=[
('patterns-text/TEXT.md',"[source, p. 63; R_ω is defined just before, by α ≤ₙ β iff R_ω|α is a Σₙ-elementary substructure of R_ω|β, for all n ∈ ω]. The core is the set of ordinals that occur in least copies; for R_ω it is not defined separately on that page. That paper has addition in the language. Section 5 gives the direction \"at least\", with and without addition, in Lean except for reading the definitions. It also shows that the whole core of R_ω is longer than that ordinal, if copies have to keep all relations; so a notation system for exactly this ordinal can then use only a part of the core.",
"""[source, p. 63; R_ω is defined just before, by α ≤ₙ β iff R_ω|α is a Σₙ-elementary substructure of R_ω|β, for n ∈ ω]. That paper has addition in the language. Section 5 supports this in one direction: the core reaches at least that ordinal, with and without addition, in Lean except for reading the definitions.
  *Which core is meant* is not settled by the paper. Its section 2 defines the core of a structure as the union of the finite substructures that have no smaller isomorphic copy [source, p. 6]. Taken word for word for R_ω with all its relations, this is the core that is longer than the ordinal of Z₂ (section 5). But the same section speaks of structures for a finite language [source, p. 5], and R_ω has infinitely many relations. If each finite set is compared for finitely many of them, we know "at least", and equality is open. Also, a longer core can still yield a notation system for this ordinal, from a part of it. So section 5 does not refute the expectation; it shows where the definition matters.
  In 2009 Carlson notes that the core of R_ω is in general not an initial segment of the ordinals, and for this reason changes the relations [source, section 16]. Our theorems are about the unchanged ones. We found no text that speaks of pairs with x ≤ₖ y for all k, or that compares the two lengths [N:romega-literature]."""),
('romega-z2/NOTE.md',"its core is not defined separately on that page (the rest of the paper was not read again). Whether copies are to keep all relations or finitely many at a time is therefore our choice; both versions are here.",
"its core is not defined separately on that page. The general definition on p. 6, taken word for word, gives `Core`; but p. 5 speaks of structures for a finite language, so the paper does not settle whether copies are to keep all relations or finitely many at a time (`../romega-literature/NOTE.md`). Both versions are here."),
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
