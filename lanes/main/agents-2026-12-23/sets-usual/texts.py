#!/usr/bin/env python3
"""Old and new page texts of sets-usual.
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
# Item 1: the table and the texts beside it.
T['1'] = [
(WB, "| S has no derivation of the empty sequent | | no | no | yes | `sSent` |\n",
     "| S has no derivation of the empty sequent; the usual system with variables for sets, on codes, does not derive ⊥; the two are equivalent | | no | no | yes | `Gts.Unp.u2_s_iff_prv`, `Gts.Unp.u2_between` |\n"),
(WB, "for the usual Peano arithmetic on codes `Unprov.pa_con_unprov`. The reason for every",
     "for the usual Peano arithmetic on codes `Unprov.pa_con_unprov`, for the usual system with variables for sets `Gts.Unp.u2_between`. The reason for every"),
(WB, "or the finite form for tapes either [`Gts.Unp.sox_nd`, `Gts.Unp.sox_finite`].",
     "or the finite form for tapes, nor the last row [`Gts.Unp.sox_nd`, `Gts.Unp.sox_finite`, `Gts.Unp.sox_u2`]."),
(WB, "*What is not shown:* the system is given on codes only;",
     "Conversely, the usual system derives, on codes, what S derives: t ∈ {x : A} is written as ∀x(x = t → A(x)), and where a rule of S puts {x : A} for X, comprehension gives a set with the same members [`Gts.Hil.der_hv`]. So RCA₀ derives that S has no derivation of the empty sequent if and only if the usual system does not derive ⊥ [`Gts.Unp.u2_s_iff_prv`], and ACA₀ with induction for all formulas derives neither [`Gts.Unp.sox_u2`; no second reader yet for this and the two names before]. *What is not shown:* the system is given on codes only;"),
(RM, "Open: the same for `u2Sent`, the consistency of the usual system with set variables on codes.",
     "Nor does it derive `u2Sent`, the consistency of the usual system with set variables on codes, which is equivalent over RCA₀ to that of S (`sox_u2`, `u2_s_iff_prv`) [Lean, no second reader yet; N:sets-usual]."),
]
LOGTEXT = """
**sets-usual** (24 December 2026, Claude Opus 5.6, subagent). In every model of RCA₀ the usual second-order arithmetic on codes (`Gts.Hil`: set variables, comprehension as axioms, no set terms) derives what the sequent system S with set terms derives (`Gts.Hil.der_hv`). So RCA₀ derives `u2Sent ⟺ sSent` (`u2_s_iff_prv`), and ACA₀ with induction for all formulas (`SOx`) derives neither `u2Sent` nor the equivalent sentence `u2Pi1` of the form ∀x θ (`sox_u2`); ACA₀ does not derive `u2Sent`, Π¹₁-CA₀ does (`u2_between`). [Lean, no second reader yet.] Not covered: systems above `SOx`; a theorem that the coded axioms are those of `SOx`. Modules `RoadWeakBaseUnpSetU{Cal,Rev,Rpl,Main,Con}`; N:sets-usual.
"""  # to be added at the end of lanes/main/cross-root/LOG.md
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
