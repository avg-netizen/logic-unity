#!/usr/bin/env python3
"""Old and new page texts of core-two-plain.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
A = 'lanes/main/agents-2026-12-23/'
TX, RD = A + 'additive-text/TEXT.md', 'ROADMAP-DETAILS.md'
N = 'N:core-two-plain'
T = {}
T['details'] = [
(RD, "where the orders are given by a program on finite data; by hand remains only that",
     f"where the orders are given by a program on finite data; the same from plain definitions, for every way to carry out the rules, `RoadCoreTwoPlain`, proved as `CoreTwo.coreTwo`, and there "
     f"the orders are computable in mathlib's sense, uniformly in k, `Recursive` [Lean, no second reader yet; {N}]; by hand remains only that"),
]
T['program'] = [
(TX, "The program is part of our files (`stg`, `names`), and Lean proves that it computes this construction for a list e of the required kind. That the resulting order is recursive in the formal sense "
     "is clear from the program, but is not itself a theorem in Lean.",
     "The program is part of our files (`stg`, `names`; in the plain form `prog`), and Lean proves that it computes this construction for a list e of the required kind. The orders C_k^∞ are recursive in "
     "the formal sense, uniformly in k: there is one computable relation R(k, x, y) on the natural numbers which for each k is a copy of C_k^∞ [Lean: `CoreTwo.Recursive`]."),
]
T['theorem'] = [
(TX, "> **Theorem B1** [Lean: `core_generated_prog`, `core_type_prog`].", "> **Theorem B1** [Lean: `CoreTwo.coreTwo`; in the library `core_generated_prog`, `core_type_prog`]."),
(TX, "> A statement of the generated orders from plain definitions, for readers who want to check this theorem without our library, is in preparation: *[file name to be entered here: lane C, `core-two-plain`]*.",
     "> For readers who want to check this theorem without our library, `RoadCoreTwoPlain` states it from plain definitions. There the rules are given as a relation between two stages, and the theorem "
     "holds for every sequence of steps in which each step that is allowed at some time is carried out then or later. The names of the new points do not matter."),
]
T['files'] = [
(TX, "| B1 | *[lane C, `core-two-plain`: file name to be entered]* | `RoadCoreGen.core_generated_prog`, `core_type_prog`, `cp_wo` |",
     "| B1 | `RoadCoreTwoPlain` (stages, the three rules, C_k^∞, the program, computability), with sections 1 and 3 of `RoadOrderThreePlain` and `HasType` of `RoadStrengthPlain` | `CoreTwo.coreTwo`. "
     "In the library: `RoadCoreGen.core_generated_prog`, `core_type_prog`, `cp_wo` |"),
(TX, "**Not in Lean:** section 6; that the listed order of section 4 is recursive in the formal sense; everything that speaks of theories,",
     "**Not in Lean:** section 6; everything that speaks of theories,"),
]
T['notes'] = [
(A + 'count-two/NOTE.md', "Ω(L_k) is recursive in it.",
     "Ω(L_k) is recursive in it. (Since then in Lean, for the isomorphic orders of `../core-two-plain/NOTE.md`: `CoreTwo.Recursive`. That the theory sees this isomorphism is not counted; see section 4 there.)"),
]
LOGTEXT = f"""**core-two-plain** (25 December 2026, Claude, Opus 5.6; lane C). The generated orders C_k^∞ for the core of R₂⁺, stated from plain definitions in `RoadCoreTwoPlain` (definitions and statements only; it imports `RoadStrengthPlain` and mathlib): stages, the three rules as a relation between two stages, C_k^∞, and a program as a second statement. Proved as `CoreTwo.coreTwo` [Lean, no hypotheses, no second reader yet; axioms propext, Classical.choice, Quot.sound; official build passed]: each C_k^∞ is a well-order whose type depends only on k; it is isomorphic to exactly one initial segment of the core; the core is the union of these segments; its type is the supremum of their types. This holds for every sequence of steps in which each allowed step is carried out at some time, with free names for the new points; this is more general than the earlier form with a list of tasks. New: the orders are computable in mathlib's sense, uniformly in k (`Recursive`; the relation is primitive recursive, `rkP`). Six modules `RoadCoreTwoPlain*`. By hand remains that Π¹₂-CA₀ proves each single C_k^∞ to be well-ordered (N:count-two). That count is written for lane B's form of the orders; that the theory also sees the isomorphism with the computable order of this file is not counted (section 4 of the note). Rows 33 and 35 to 38 not touched; no safeguard stop. Note: {N}."""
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
