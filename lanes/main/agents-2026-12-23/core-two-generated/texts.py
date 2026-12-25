#!/usr/bin/env python3
"""Old and new page texts of core-two-generated.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
A = 'lanes/main/agents-2026-12-23/'
TX, PT, RD = A + 'additive-text/TEXT.md', A + 'patterns-text/TEXT.md', 'ROADMAP-DETAILS.md'
N = 'N:core-two-generated'
T = {}
T['details'] = [
(RD, "by hand remain the count of the strength, one β₂-model for each point, and the way from the generated orders to the core; the proof uses Carlson's relations of 2009, whose core "
     "has the same type by his categoricity theorem, arXiv 1104.1686, and the hypotheses of that theorem hold for our relations, `RoadCarlson.hyp_canon` [Lean, N:carlson-variant])",
     "the core is the union of these generated orders, each an initial segment, and its type is the supremum of their types, `RoadCoreGen.core_generated_prog`, `core_type_prog` "
     f"[Lean, no hypotheses, no second reader yet; {N}], where the orders are given by a program on finite data; by hand remains only that Π¹₂-CA₀ proves each single one of them to be "
     "well-ordered, one β₂-model for each point (N:count-two); Carlson's relations of 2009 are no longer needed for this, but their core has the same type by his categoricity theorem, "
     "arXiv 1104.1686, whose hypotheses hold for our relations, `RoadCarlson.hyp_canon` [Lean, N:carlson-variant])"),
]
T['intro'] = [
(TX, "Of the upper bound, for n = 2, the construction in 5.3 to 5.6 is checked in Lean 4; the count of the strength and the reduction in 5.2 are by hand.",
     "Of the upper bound, for n = 2, the reduction in 5.2 and the construction in 5.3 to 5.6 are checked in Lean 4; the count of the strength is by hand."),
]
T['section5'] = [
(TX, "By hand are the reduction in 5.2 and the claim that Π¹₂-CA₀ is enough, that is, that each use costs",
     "The reduction in 5.2 is in Lean, too: the core is the union of the generated orders, each an initial segment. By hand is the claim that Π¹₂-CA₀ is enough, that is, that each use costs"),
]
T['reduction'] = [
(TX, "It is an initial segment of R₂⁺ and contains the least copy of C_k (14.8, 14.9).",
     "It is an initial segment of R₂⁺ and contains the least copy of C_k (14.8, 14.9). In Lean this is proved for the elementary relations directly, without Carlson's theorems: "
     "each C_k^∞, given by a program on finite data, is isomorphic to an initial segment of the core; the core is the union of these segments; and its type is the supremum of their types [Lean]."),
]
T['patterns'] = [
(PT, "the construction of the chains is in Lean, N:chains-two-lean; the count of the strength is by hand",
     f"the construction of the chains is in Lean, N:chains-two-lean, and so is the way from the generated orders to the core, {N}; the count of the strength is by hand"),
]
T['notes'] = [
(A + 'chains-two-lean/NOTE.md', "and that the generated order is computable for a computable list of tasks.",
     "and that the generated order is computable for a computable list of tasks. Since then in Lean: `../core-two-generated/NOTE.md` (`core_generated_prog`, `core_type_prog`; the order is given by a program)."),
(A + 'count-two/NOTE.md', "for the order as defined in Lean this is lane C's bridge, **not checked here**",
     "for the order as defined in Lean this is lane C's bridge, not checked here; since then in Lean, `../core-two-generated/NOTE.md`"),
]
LOGTEXT = f"""**core-two-generated** (25 December 2026, Claude, Opus 5.6; lane C). The core of R₂⁺ is the union of the generated orders C_k^∞ (k = 0, 1, 2, …), each isomorphic to an initial segment of the core, and its order type is the supremum of their types (`RoadCoreGen.core_generated_prog`, `core_type_prog`; Lean, no hypotheses, no second reader yet; eleven modules `RoadCoreGen*`, on top of lane B's `RoadFreeExt*`). The orders are given by a program on finite data: non-increasing lists over the rational numbers that `stg k n` lists. The program is proved to carry out lane B's generation with a fair list of tasks (`rep_all`, `el_fair`). Mathlib's formal predicate `Computable` was not used. The theorem is about the elementary relations directly, so for the upper bound neither Carlson 2009, 14.8 to 14.10, nor the categoricity theorem is needed any more. Outside Lean remains one statement for Core(R₂⁺) ≤ |Π¹₂-CA₀|: that Π¹₂-CA₀ proves each single C_k^∞ to be well-ordered [hand, N:count-two]. No safeguard stop. {N}."""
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
