#!/usr/bin/env python3
"""Old and new page texts of order-three-plain.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:order-three-plain'
TX = 'lanes/main/agents-2026-12-23/walls3-text/TEXT.md'
PL = "`RoadOrderThreePlain`"
U = (f"The theorems on order 3 can be read in one file that imports only mathlib, {PL} (relations by Σₖ-elementarity over mathlib's formulas, patterns, coverings, copies, core, walls, law; "
     f"15 statements, proved together as `OrderThree.orderThree` [Lean, {N}]). The note lists where our notions and the printed ones differ; "
     "the main point: Carlson 2009 works with a relation of his own for order 2, whose equivalence with Σₙ he announces only, and we claim nothing for it")
G = f"The gap of the pure core for n ≥ 3 holds for the core by isomorphisms too (`OrderThree.gap_pure` [Lean, {N}]); with addition and n ≥ 4 only for the core by coverings"
T = {}
T['targets'] = [
(OT, "so the walls there are explicit, given w(g) (`law_between`). Below Γ₀ nothing is open (`law_explicit`).",
     f"so the walls there are explicit, given w(g) (`law_between`). Below Γ₀ nothing is open (`law_explicit`). {U}. {G}."),
]
T['roadmap'] = [
(RM, "(`pattern_least` [Lean, N:isominimal-three]).", f"(`pattern_least` [Lean, N:isominimal-three]). All statements on order 3 from plain definitions: {PL} [Lean, {N}]."),
]
T['details'] = [
(RD, "`occurs_iff` [Lean, N:patterns-add-occur]).", f"`occurs_iff` [Lean, N:patterns-add-occur]). {U}. {G}."),
]
T['text'] = [
(TX, "`P` stands for `RoadWalls3Patterns` (abstract patterns),",
     f"All theorems of this text are stated from plain definitions, with mathlib only, in {PL} and proved in `RoadOrderThreePlainProof` (`orderThree`). In the table "
     "`P` stands for `RoadWalls3Patterns` (abstract patterns),"),
]
LOGTEXT = f"""**order-three-plain** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, `RoadOrderThreePlain`, `RoadOrderThreePlainBase`, `RoadOrderThreePlainSets`, `RoadOrderThreePlainProof`]. The results on order 3 from plain definitions in one file that imports only mathlib: the relations ≤ₖ by recursion and Σₖ-elementarity with mathlib's formulas, with and without the graph of addition; patterns, coverings, copies, closed sets, the core, hard walls, the law. 15 statements, proved together as `orderThree`. The bridge is `le_canon`: the plain relation is the row of the project, for every order. New is the gap of the pure core for every n ≥ 3 with the core defined by isomorphisms, as printed (`gap_pure`); so far it was proved for coverings, and for isomorphisms with n = 3. Carlson's and Wilken's definitions of isominimal agree for order 3 (`SameNotion`). The note lists 14 points where our notions and the printed ones differ. The main one: Carlson 2009 uses for order 2 a relation defined by finite sets, and announces its equivalence with Σₙ without proof; our results are for Σₙ. With addition and n ≥ 4 the gap is proved for the core by coverings only."""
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
