#!/usr/bin/env python3
"""Old and new page texts of empty-hypotheses.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
N = 'N:empty-hypotheses'
FR = 'I1-FRONTIER.md'
CR, NT = 'lean/LogicUnity/CrossRepo/', 'tracks/A-reflection-algebra/notes/'
T = {}
T['frontier'] = [
(FR, "(parts conditional on stated interfaces: see the notes, in particular `A-R1365`, `A-R1369`, `A-R1370`;",
     f"(parts conditional on stated interfaces: see the notes. The conditional parts of `A-R1365` (Carlson 2001, 6.6 to 6.11) and `A-R1369` (Carlson 2016, part II, 4.4) are void: their records `Sec5CoreInterface` and `Thm44Context` have no instance, `RoadEmptyHypotheses.sec5_empty`, `thm44_empty` [Lean], {N}; the record of `A-R1370` is consistent, but not shown for the real core;"),
(FR, "(`thm_3_36_full_of_crux`, or equivalently `MtsLexMaxAll` = Lemma 3.29(3) / `MtsRejectAll`).",
     "(`thm_3_36_full_of_crux`, or equivalently `MtsLexMaxAll` = Lemma 3.29(3) / `MtsRejectAll`). Later: any `CruxConfig` refutes these hypotheses, and a candidate for one is on paper; if it exists, the reductions say nothing (`A-R1177`)."),
]
T['headers'] = [
(CR+'RnCarlson2001Sec6Amalgamation.lean', "   amalgamations of covered patterns, cleanly parameterized over the §5 core interface\n   `Sec5CoreInterface`.",
     "   amalgamations of covered patterns, cleanly parameterized over the §5 core interface\n   `Sec5CoreInterface`. **This record has no instance** (`RoadEmptyHypotheses.sec5_empty`), so the\n   theorems that take it, here and in item 6, say nothing as they stand."),
(CR+'RnCarlsonPart2SecondRecurrence.lean', "**conditional on `Thm44Context`**.",
     "**conditional on `Thm44Context`**.\n**This record has no instance** (`RoadEmptyHypotheses.thm44_empty`), so they say nothing as they stand."),
]
T['notes'] = [
(NT+'A-R1365.md', "the prose of the memo below was not refereed separately.",
     f"the prose of the memo below was not refereed separately.\n**Correction (2026-12-25):** `Sec5CoreInterface` has no instance (`RoadEmptyHypotheses.sec5_empty`), so the theorems with it (6.6 to 6.11) say nothing as they stand ({N})."),
(NT+'A-R1369.md', "the prose of the memo below was not refereed separately.",
     f"the prose of the memo below was not refereed separately.\n**Correction (2026-12-25):** `Thm44Context` has no instance (`RoadEmptyHypotheses.thm44_empty`), so Theorem 4.4 in this form says nothing as it stands ({N})."),
]
LOGTEXT = """**empty-hypotheses** (25 December 2026, Claude, Opus 5.6; lane A) [Lean, no hypotheses; `RoadEmptyHypotheses`]. One pass by a script over the records and named propositions that theorems on the pages take as hypotheses. Two more records have no instance: `Sec5CoreInterface` in `RnCarlson2001Sec6Amalgamation` (`sec5_empty`: it asks for a greatest element of every covered set, and the empty set is covered) and `Thm44Context` in `RnCarlsonPart2SecondRecurrence` (`thm44_empty`: `JBar` in one field where `J` is meant). So Carlson 2001, 6.6 to 6.11, and Carlson 2016, part II, 4.4, say nothing in our conditional forms; the published theorems are not touched. Undecided: `MuCruxAll`, `MtsRejectAll`, `MtsLexMaxAll`, `CoreRest42` (Wilken 2021, 3.36), `GenForests`, and the outside facts `RoadIblpFacts.Facts`. The rest on the pages looks harmless or belongs to a blocked row."""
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
