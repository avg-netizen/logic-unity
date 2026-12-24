#!/usr/bin/env python3
"""Old and new page texts of read-unprovable.
texts.py          : checks that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
RM, WB = 'ROADMAP.md', 'lanes/main/weak-base/EXPOSITION.md'
T = {}
# 1: the wrong passage (section 6)
T['1'] = [
(WB, "- **No independence** beyond the last point, and no consistency strength: it is not claimed that RCA₀ alone does not prove the well-order of the canonical tapes.",
     "- **Independence** is shown only where Gödel's second theorem gives it: neither RCA₀ nor ACA₀, also with induction for all formulas, derives that no sequence of canonical tapes descends [`Unprov.eps_unprov`, `Gts.Unp.sox_nd`; read by `read-unprovable`], and neither RCA₀ nor ACA₀ derives the finite forms in section 2. The last point is a further case, with two quoted theorems. No exact consistency strength is claimed."),
]
# 2: section 2, wording and reading status
T['2'] = [
(WB, "But neither Peano arithmetic nor ACA₀ derives the finite statement, for the terms over c and f or over c, g and f [`Unprov.finite_unprov`; no second reader yet]. The reason is Gödel's second theorem: Peano arithmetic does not derive that the coded system PAT has no derivation of the empty sequent [`Unprov.pax_pat`], and the finite statement implies this.",
     "But neither Peano arithmetic nor ACA₀ derives the finite statement, for the terms over c and f or over c, g and f [`Unprov.finite_unprov`; read by `read-unprovable`]. Here Peano arithmetic is a list of sentences in 0, 1, +, · and <: the eight elementary axioms of RCA₀, and induction for every formula without variables for sets [`Unprov.PAx`]; and \"does not derive\" means that no derivation from finitely many axioms exists. The reason is Gödel's second theorem: Peano arithmetic does not derive that the coded system PAT has no derivation of the empty sequent [`Unprov.pax_pat`], and the finite statement implies this. For ACA₀ it follows, because what ACA₀ derives without variables for sets, Peano arithmetic derives [`Unprov.cons_aca`]."),
(WB, "ACA₀ with induction for all formulas does not derive the finite statement for the terms over c, g and f either [`Gts.Unp.sox_finite`; no second reader yet]; here the coded system is the sequent system S with set terms, and it does not derive that S has no derivation of the empty sequent [`Gts.Unp.sox_s`].",
     "ACA₀ with induction for all formulas, also those with ∀X, does not derive the finite statement for the terms over c, g and f either [`Gts.Unp.sox_finite`; read by `read-unprovable`]. The proof is the same with the system S from the part on variables for sets in place of PAT: ACA₀ with this induction does not derive that S has no derivation of the empty sequent [`Gts.Unp.sox_s`]. For the terms over c and f alone nothing is said about this larger system."),
(WB, "| **Neither Peano arithmetic nor ACA₀ derives the finite form**, with the bound k + i or 2^(k^(i+1)) | | (a statement about derivations) `Unprov.finite_unprov` | |",
     "| **Neither Peano arithmetic nor ACA₀, also with induction for all formulas, derives the finite form**, with the bound k + i or 2^(k^(i+1)) | | (a statement about derivations) `Unprov.finite_unprov`, `Gts.Unp.sox_finite` | `read-unprovable` |"),
]
# 3: ROADMAP, row 9
T['3'] = [
(RM, "(`finite_unprov` [Lean, no second reader yet], by Gödel's second theorem for the coded system PAT, `condPA`; N:godel-conditions, N:godel-d3)",
     "(`finite_unprov` [Lean, second reader N:read-unprovable], by Gödel's second theorem for the coded system PAT, `condPA`; N:godel-conditions, N:godel-d3)"),
(RM, "(`sox_finite` [Lean, no second reader yet], with the coded system S with set terms, `condS`; N:godel-sets)",
     "(`sox_finite` [Lean, second reader N:read-unprovable], with the coded system S with set terms, `condS`; N:godel-sets)"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or list(T)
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
