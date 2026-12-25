#!/usr/bin/env python3
"""Old and new page texts of isominimal-three-add.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:isominimal-three-add'
U = ("Minimal copies are unique in R₂ and R₃ with addition too: every finite set closed under summands has an isomorphic copy inside the core that lies below all its coverings "
     f"(`RoadWallsAddUnique.unique_add`, `isoCopy_add` [Lean, {N}])")
T = {}
T['targets'] = [
(OT, "So the answer of this section holds for the pure relations only.", f"So the answer of this section holds for the pure relations only. {U}."),
(OT, "it adds no relation (`unique_three`, `isoCopy_three`, `pattern_least` [Lean, N:isominimal-three]).",
     f"it adds no relation (`unique_three`, `isoCopy_three`, `pattern_least` [Lean, N:isominimal-three]); it is also the least covering for the rows one to three of every pure Rₙ, n ≥ 3 (`pattern_least_rows` [Lean, {N}])."),
]
T['roadmap'] = [
(RM, "With addition minimal coverings of order 3 are exact (`minimal_exact_add` [Lean]);", f"With addition minimal coverings of order 3 are exact and unique (`minimal_exact_add`, `unique_add` [Lean, {N}]);"),
]
T['details'] = [
(RD, "Open: whether minimal copies are unique in R₃ with addition.", f"{U}. Open: whether every abstract pattern of order 3 with addition occurs."),
(RD, "`core_not_initial` [Lean, N:isominimal-three]; uniqueness open)", f"`core_not_initial` [Lean, N:isominimal-three]; minimal copies are unique, `unique_add` [Lean, {N}])"),
]
LOGTEXT = f"""**isominimal-three-add** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, `RoadWallsAddUnique`, `RoadWallsAddUniqueCore`]. With addition, too, minimal copies are unique, for the orders 2 and 3: every finite set of ordinals closed under summands has a pointwise least covering, which is an isomorphic copy for rows and sums and lies in the core. For order 2 this is Carlson 2009, Theorem 14.10 (over his arithmetic base); for order 3 it is his theorem on isominimal copies carried over. The proof is that for pure R₃; new is only that the repair may be made on an initial part of the set, since sums in a moved part have lower terms with places of their own. The pure proof was stated again for the rows one to three of every pure Rₙ, n ≥ 3 (`pattern_least_rows`: the same least covering as in R₃); nothing is said on rows from four on. The text for outside readers (`walls3-text/TEXT.md`, a draft, not sent) now has the whole proofs of uniqueness and of the gaps of the core in words; the gaps are credited to Carlson 2009, section 16, and Wilken 2020, read in the chapter. Open: whether every abstract pattern of order 3 with addition occurs, and which ordinals are missing in the core."""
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
