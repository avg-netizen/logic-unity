#!/usr/bin/env python3
"""Old and new page texts of carlson-variant.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
A = 'lanes/main/agents-2026-12-23/'
TX, RD = A + 'patterns-text/TEXT.md', 'ROADMAP-DETAILS.md'
N = 'N:carlson-variant'
T = {}
T['details'] = [
(RD, "in Lean: the core is bounded exactly by the chains of points in ≤₂, `RoadChainsTwo.core_two_lt_iff`)",
     "in Lean: the core is bounded exactly by the chains of points in ≤₂, `RoadChainsTwo.core_two_lt_iff`; the proof uses Carlson's relations of 2009, whose core "
     f"has the same type by his categoricity theorem, arXiv 1104.1686, and the hypotheses of that theorem hold for our relations, `RoadCarlson.hyp_canon` [Lean, {N}])"),
]
T['text'] = [
(TX, "[hand, read twice, with Carlson 2009 and theorems of Simpson's book as sources; N:chains-two, N:read-chains-two].",
     "[hand, read twice, with Carlson 2009 and theorems of Simpson's book as sources; N:chains-two, N:read-chains-two]. Carlson 2009 defines ≤₁ and ≤₂ by "
     "reflection of finite sets; the core of the elementary relations has the same order type (Carlson, *Categoricity for patterns of order 2*, arXiv 1104.1686; "
     f"its hypotheses for our relations are `RoadCarlson.hyp_canon` [Lean, {N}])."),
]
T['notes'] = [
(A + 'compensation/NOTE.md', "It rests on two readings: that Carlson's variant of ≤ₖ gives the same core as the elementary one, and that `canonicalCoreType 2 true` is that core.",
     "It rests on two readings: that Carlson's variant of ≤ₖ gives the same core as the elementary one (since then: in print, arXiv 1104.1686, with its hypotheses in "
     "Lean, `../carlson-variant/NOTE.md`), and that `canonicalCoreType 2 true` is that core (compared there with Definition 2.6)."),
]
LOGTEXT = f"""**carlson-variant** (25 December 2026, Claude, Opus 5.6; lane C). Carlson 2009 defines ≤₁, ≤₂ by reflection of finite sets, our Lean by Σ₁- and Σ₂-elementarity. The cores have the same order type: in print, Carlson, arXiv 1104.1686, Corollaries 0.8 and 0.9 (found by lane D). There the hypotheses for the elementary relations get one sentence; they are now in Lean (`RoadCarlson.inf₁_of_row`, `inf₂_of_row`, `hyp_canon`; no hypotheses, no second reader yet), with Definition 5.3 as printed (`Inf₁`, `Inf₂`). One word of the print is a misprint: with it a ≤₂ b would hold for no a < b (`not_literal`). Not proved, here or in what we found in print: that the relations are equal on all ordinals; nothing of ours needs it. The categoricity theorem itself is cited, not in Lean. [{N}]"""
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
