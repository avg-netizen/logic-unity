#!/usr/bin/env python3
"""Old and new page texts of walls-add-law.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:walls-add-law'
TX = 'lanes/main/agents-2026-12-23/walls3-text/TEXT.md'
U = (f"**The walls with addition** [Lean, no hypotheses, {N}; for order 1 the enumeration is Wilken 2007, Lemmas 3.3 and 3.4]. For every order n ≥ 1: call κ a root if it is 0 or indecomposable and no smaller ordinal is ≤₁ κ. "
     "If κ is the greatest root ≤ i, then w(i) = w(κ) + (i − κ), and w(κ) is the last ordinal with κ ≤₁ w(κ) (`RoadWallsAddLaw.walls_enumerated`). "
     "For order 1 and κ = φ_ζ(x), ζ, x < κ: w(κ) = κ·(1 + ζ) + s + d, with d the last exponent of x, and s = 0 unless 1 + ζ = ω^σ, then the last exponent of σ (`law_one`). "
     "For orders n ≥ 2 the walls are the same up to the number Θ₁, the least ordinal ≤₁ all later ones in order 1 (`below_first`), and w(Θ₁) is the target of the first pair of ≤₂ (`at_first`). Open: the values at later roots")
T = {}
T['targets'] = [
(OT, "\n**The law for the walls of order 3** [Lean, no hypotheses, N:walls3-law].", f"\n{U}.\n\n**The law for the walls of order 3** [Lean, no hypotheses, N:walls3-law]."),
]
T['details'] = [
(RD, "\n- *One law for all levels, order 3* [Lean, no hypotheses, N:walls3-law].", f"\n- {U}.\n- *One law for all levels, order 3* [Lean, no hypotheses, N:walls3-law]."),
]
LOGTEXT = f"""**walls-add-law** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, `RoadWallsAddLaw`]. The hard walls with addition have a law, and their enumeration is simpler than in the pure case: for every order, w(i) = w(κ) + (i − κ) for the greatest root κ ≤ i, and w(κ) is the last point that κ reaches. For order 1 this is printed (Wilken 2007). The values for order 1 at κ = φ_ζ(x) are κ·(1 + ζ) + s + d (`law_one`); the three cases were already in the sibling library, new is the common formula and the link to the walls. For orders n ≥ 2 nothing changes up to the first pair of ≤₂, whose target is the wall with number Θ₁ (`below_first`, `at_first`). The values at later roots are not proved; the same formula is expected there."""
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
