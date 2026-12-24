#!/usr/bin/env python3
"""Old and new page texts of godel-conditions.
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
T = {}
DONE = []  # entered by the main thread
WB, LG = 'lanes/main/weak-base/EXPOSITION.md', 'lanes/main/cross-root/LOG.md'
T['5'] = [
(RM, "an implication that Peano arithmetic derives itself (`ftc_pa_pax`, no second reader; N:finite-unprovable). Open: that these systems do not derive the finite form; of the conditions of Gödel's second theorem, D3 is derived from D1 for formulas with free variables (`d3_of` [Lean, no second reader yet]; N:godel-d3); D1 and the fixed point are missing. The two",
     "an implication that Peano arithmetic derives itself (`ftc_pa_pax`, no second reader; N:finite-unprovable). **Neither Peano arithmetic nor ACA₀ derives these finite forms** (`finite_unprov` [Lean, no second reader yet], by Gödel's second theorem for the coded system PAT, `condPA`; N:godel-conditions, N:godel-d3). Open: the same for the system with set variables. The two"),
(WB, "That Peano arithmetic does not derive the finite statement is not proved here: Gödel's second theorem for it is not in the library.",
     "But neither Peano arithmetic nor ACA₀ derives the finite statement, for the terms over c and f or over c, g and f [`Unprov.finite_unprov`; no second reader yet]. The reason is Gödel's second theorem: Peano arithmetic does not derive that the coded system PAT has no derivation of the empty sequent [`Unprov.pax_pat`], and the finite statement implies this. For the system with variables for sets the same is not proved here."),
(WB, "| The finite form with the larger bound 2^(k^(i+1)) in place of k + i implies the one with k + i |",
     "| **Neither Peano arithmetic nor ACA₀ derives the finite form**, with the bound k + i or 2^(k^(i+1)) | | (a statement about derivations) `Unprov.finite_unprov` | |\n| The finite form with the larger bound 2^(k^(i+1)) in place of k + i implies the one with k + i |"),
(LG, "Hypothesis `Gen`: the first condition for formulas with free variables (claim `godel-conditions`). Σ⁰₁ induction in the model is enough.",
     "Hypothesis `Gen`: the first condition for formulas with free variables (claim `godel-conditions`). Σ⁰₁ induction in the model is enough.\n\n**24 December, godel-conditions** (component 5) [Lean, no second reader yet; N:godel-conditions]. `Gen` holds (`gen`), and all conditions of Gödel's second theorem stand for the coded system PAT (`condPA`). So Peano arithmetic does not derive `patArSent` (`pax_pat`), and neither it nor ACA₀ derives the finite forms `ftcSent`, `ftmSent`, `flmArSent`, `ffmArSent` (`finite_unprov`); ACA₀ derives neither `epsSent` nor `ndSent` (`eps_unprov`). Not proved: the same for `paArSent` and for the system with set variables (claim `godel-sets`). Modules `RoadWeakBaseUnprov*`."),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
