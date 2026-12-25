#!/usr/bin/env python3
"""Old and new page texts of patterns-add-occur.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:patterns-add-occur'
TX = 'lanes/main/agents-2026-12-23/walls3-text/TEXT.md'
U = ("Every abstract pattern of order 2 or 3 with addition occurs as a finite set of ordinals closed under summands, inside the core and below all its coverings; "
     f"the laws of such a pattern are necessary and sufficient (`RoadWallsAddPat.occurs`, `occurs_iff` [Lean, {N}])")
T = {}
T['targets'] = [
(OT, "`isoCopy_add` [Lean, N:isominimal-three-add]).", f"`isoCopy_add` [Lean, N:isominimal-three-add]). {U}."),
]
T['roadmap'] = [
(RM, "(`minimal_exact_add`, `unique_add` [Lean, N:isominimal-three-add]);",
     f"(`minimal_exact_add`, `unique_add` [Lean, N:isominimal-three-add]), and every abstract pattern with addition occurs (`RoadWallsAddPat.occurs` [Lean, {N}]);"),
]
T['details'] = [
(RD, "Open: whether every abstract pattern of order 3 with addition occurs.", f"{U}."),
]
T['text'] = [
(TX, "- The proof is the one of section 9, for the indecomposable points.",
     "- Every abstract pattern of order 2 or 3 with addition occurs as a closed set, and the least one lies in the core. Such a pattern is a finite linear order in which each point has a list of terms, with rows. "
     "The lists are those of a finite closed set of ordinals (this can be said without ordinals: the terms are indecomposable, no list increases, the order is the lexicographic one, and each point with two or more terms is a sum of two smaller points). "
     "The rows satisfy the laws of a pure pattern, and if x ≤ₖ y with x < y, then x is indecomposable, and for k ≥ 2 also y. For order 2 these are the laws of Carlson 2009, Definition 5.6. "
     "They are also necessary. The proof of exactness uses only them, and a covering is found by putting the indecomposable points on a chain of ordinals that are ≤ₙ each other.\n"
     "- The proof is the one of section 9, for the indecomposable points."),
(TX, "with addition `A3`, `AC`, `AQ`, `AG` for `RoadWallsAdd` followed by `Three`, `Core`, `Unique`, `Gap`.",
     "with addition `A3`, `AC`, `AQ`, `AG` for `RoadWallsAdd` followed by `Three`, `Core`, `Unique`, `Gap`, and for abstract patterns `RoadWallsAddPat.min_exact`, `occurs`, `occurs_iff`."),
]
LOGTEXT = f"""**patterns-add-occur** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, `RoadWallsAddPat`, `RoadWallsAddPatOccurs`]. Every abstract pattern of order 3 with addition occurs as a finite set of ordinals closed under summands; there is one inside the core that lies pointwise below all coverings of the pattern. The same for order 2, where it is Carlson 2009 (Lemma 15.11 with Theorem 14.10, for his definition of the relations). A pattern is a finite linear order with a list of terms for each point and with rows; the laws for rows are those of Carlson 2009, Definition 5.6, with one row more, and the laws for sums are stated by lists, without ordinals. The laws are necessary and sufficient (`occurs_iff`), so no law is missing. The proof of exactness with addition used only these laws and was carried over as it stood; a covering is found on a chain of ordinals that are ≤₃ each other. With this the theorem for order 3 (laws, exactness, uniqueness, occurrence) stands in both languages, pure and with addition. Still open for order 3: which ordinals are missing in the core."""
if __name__ == '__main__':
    a = sys.argv[1:]; ap, sh = '--apply' in a, '--show' in a; ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'--- {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
