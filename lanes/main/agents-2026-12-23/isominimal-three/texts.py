#!/usr/bin/env python3
"""Old and new page texts of isominimal-three.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:isominimal-three'
SRC = "[source for order 3: Carlson 2009, section 16; Wilken 2020, end of 21.4]"
ADD = ("The core has a gap for every order n ≥ 3 with addition (`RoadWallsAddGap.core_not_initial`), so there some hard wall below a point of the core is no value "
       f"(`wall_not_value` [Lean, {N}])")
T = {}
T['targets'] = [
(OT, "Open for order 3: whether minimal coverings are unique, whether the core is an initial segment, and a program that compares values.",
     f"Minimal coverings are unique: every pattern of order 3 has a pointwise least covering, and it adds no relation (`unique_three`, `isoCopy_three`, `pattern_least` [Lean, {N}]). The core is not an initial segment of the ordinals, for any order n ≥ 3 (`RoadWalls3CoreGap.core_not_initial` [Lean, {N}]; {SRC}). Open for order 3: which ordinals below the core bound are missing in the core, and a program that compares values."),
(OT, "Whether the core of R₃ with addition has a gap is open; Carlson expects gaps in general for the elementary definition [source: Carlson 2009, section 16].",
     f"{ADD}. So the answer of this section holds for the pure relations only. Carlson had stated that gaps are to be expected for the elementary definition [source: Carlson 2009, section 16]."),
]
T['roadmap'] = [
(RM, "(`RoadWalls3Patterns.exists_exact_below`, `pattern_occurs`); uniqueness of the minimal copy is open.",
     f"(`RoadWalls3Patterns.exists_exact_below`, `pattern_occurs`), and it has exactly one minimal copy, which is pointwise least (`pattern_least` [Lean, {N}])."),
(RM, "open are the uniqueness of minimal copies and whether the core is an initial segment.",
     f"the core is not an initial segment, for any order n ≥ 3 (`core_not_initial` [Lean, {N}]; {SRC})."),
(RM, "the hard walls are the values exactly if the core has no gap (N:walls3-additive).",
     f"the core has a gap, so not all hard walls below it are values (`wall_not_value` [Lean, {N}])."),
]
T['details'] = [
(RD, "Open for order 3: uniqueness of minimal coverings, which is equivalent to Carlson's theorem on isominimal copies (`isoCopy_iff_unique_three`); whether the core is an initial segment.",
     f"Minimal coverings are unique, so Carlson's theorem on isominimal copies holds for order 3 (`unique_three`, `isoCopy_three`; for abstract patterns `pattern_least`) [Lean, {N}]. The core is not an initial segment, for any order n ≥ 3 (`core_not_initial` [Lean, {N}]; {SRC}): below the least point with a proper ≤₃-successor there is a limit of its own ≤₂-predecessors, and in every finite set one of these can take its place. Open for order 3: which ordinals below the core bound are missing."),
(RD, "Open: whether the core of R₃ with addition has a gap, and whether minimal copies are unique there.",
     f"{ADD}. Open: whether minimal copies are unique in R₃ with addition."),
(RD, "`minimal_exact_add` [Lean, N:walls3-additive]; uniqueness and gaps of the core open)",
     f"`minimal_exact_add` [Lean, N:walls3-additive]; the core has gaps, `core_not_initial` [Lean, {N}]; uniqueness open)"),
]
LOGTEXT = f"""**isominimal-three** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, `RoadWalls3Unique`, `RoadWalls3UniqueCore`, `RoadWalls3CoreGap`, `RoadWallsAddGap`]. Uniqueness for order 3: every pattern of order 3 has a pointwise least covering in pure R₃, and it adds no relation; this is Carlson's theorem on isominimal copies for order 3. The proof takes the lexicographically least covering and shows, by reflection along ≤₁ and ≤₂, that no other covering is anywhere below it. The core is not an initial segment of the ordinals, for any order n ≥ 3; for order 3 this was known (Carlson 2009, section 16; Wilken 2020), the proof here is short: a limit of ≤₂-predecessors without relations of the rows from three on is in no minimal copy. The same argument works with addition. So for every n ≥ 3 the core of Rₙ with addition has a gap, and by the criterion of N:walls3-additive some hard wall below it is no value: the theorem WALLS3 holds for the pure relations and fails with addition. Open: which ordinals below the core bound are missing in the core, uniqueness with addition, a program that compares values."""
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
