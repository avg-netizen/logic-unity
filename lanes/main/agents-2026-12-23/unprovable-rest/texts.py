#!/usr/bin/env python3
"""Old and new page texts of unprovable-rest.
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
# Item 5: the table and the texts beside it.
TABLE = """### Which system derives what

For a statement φ, "no" means: it is proved in Lean that no derivation of φ from the axioms of the system exists; "yes": that one exists. Whatever RCA₀ derives, the two others derive; whatever ACA₀ derives, Π¹₁-CA₀ derives.

| Statement | Equivalent over RCA₀: no sequence descends in … | RCA₀ | ACA₀ | Π¹₁-CA₀ | Lean |
|---|---|---|---|---|---|
| The canonical tapes are linearly ordered | | yes | yes | yes | `Uni.lin_prv` |
| For every well-order X, N(X) is a well-order (section 3) | equivalent to ACA₀ | no *(standard)* | yes | yes | `Syn.wo_prv`, `Syn.wo_prv_aca` |
| Kruskal's theorem for the terms over c, g, f; the well-order of the tapes over every base | the canonical tapes | no | no | yes | `gf_nd_iff_prv`, `nd_stp0WO_prv` |
| Kruskal's theorem for the terms over c, g, h, f, also with exchange in h | the system M | no | no | yes | `fo_mo_iff_prv`, `sw_mo_iff_prv` |
| Covering for canonical tapes | open | no | no | yes | `covc_mnext_prv`: a lower bound |
| Covering for recognized tapes; Kruskal's theorem for a class of terms over c, g, h, k, f | open | no | no | yes | `cov_nt_prv` |
| KT(Σ) | open | no | no | yes | `pi1_kt` |
| No sequence of notations descends below ε₀; below Γ₀; below φ(1,0,0,0) | these notations | no | no | yes | `epsSent`, `gamSent`, `phiSent` |
| The finite form for terms over c, g, f; for descents of canonical tapes; the two are equivalent | | no | no | yes | `Feq.ftm_fnd_iff_prv` |
| The finite form for terms over c, f; for tapes with the bound k + i; with 2^(k^(i+1)) | | no | no | yes | `ftcSent`, `flmArSent`, `ffmArSent` |
| PAT has no derivation of the empty sequent; the usual Peano arithmetic, on codes, does not derive ⊥; the two are equivalent | | no | no | yes | `Unprov.pa_pat_iff_prv`, `Unprov.pa_con_unprov` |
| S has no derivation of the empty sequent | | no | no | yes | `sSent` |

"No" and "yes" for ACA₀ and Π¹₁-CA₀ in the rows from the third on are one theorem about a list of 21 sentences [`Unprov.between` in `RoadWeakBaseUnprovRest.lean`], for the usual Peano arithmetic on codes `Unprov.pa_con_unprov`. The reason for every "no" is the same: RCA₀ derives from the statement that PAT has no derivation of the empty sequent, and by Gödel's second theorem ACA₀ does not derive this. It is not shown that Π¹₁-CA₀ is needed for any row, and nothing is said about systems between the two, except that ACA₀ with induction for all formulas does not derive the well-order of the canonical tapes or the finite form for tapes either [`Gts.Unp.sox_nd`, `Gts.Unp.sox_finite`]. The sentences without variables for sets are not all listed for Peano arithmetic: for it "no" is proved for the finite forms for terms and for tapes, and for the last row but one [`Unprov.finite_unprov`, `Unprov.pa_con_unprov`]. [No second reader yet for this table.]

"""
T['5'] = [
(WB, "## 3. Closed sets of points of one measure\n", TABLE + "## 3. Closed sets of points of one measure\n"),
(WB, "- Whether the answer for Mixed needs its hypothesis, a case of Kruskal's theorem for finite trees. The smallest case known to be enough has one constant and symbols with one and three places (section 2).",
     "- How strong the hypothesis of the answer for Mixed is, exactly. It is a case of Kruskal's theorem for finite trees. One cannot do without a hypothesis: ACA₀ does not derive the well-order of the canonical tapes, Π¹₁-CA₀ does (table at the end of section 2)."),
(WB, "Nothing is said about what RCA₀ derives without the hypothesis. In a model with nonstandard numbers d ranges",
     "Without the hypothesis RCA₀ does not derive that PAT has no derivation of the empty sequent, nor does ACA₀ [`Unprov.between`; no second reader yet]. In a model with nonstandard numbers d ranges"),
(WB, "| The same for coded derivations, in every model of RCA₀ | `Hil.hder_der` | no | `reader-1` |\n",
     "| The same for coded derivations, in every model of RCA₀ | `Hil.hder_der` | no | `reader-1` |\n| Conversely, what PAT derives, the usual system derives on codes; so \"PAT has no derivation of the empty sequent\" and \"the usual system does not derive ⊥\" are equivalent | `Hil.der_hv`, `Hil.pat_iff` | the equivalence: yes, `Unprov.pa_pat_iff_prv` in `RoadWeakBaseUnprovPaCon.lean` | no second reader yet |\n"),
(WB, "- Whether RCA₀ derives the finite form is not said, and nothing about its strength.",
     "- The exact strength of the finite form: ACA₀ does not derive it, Π¹₁-CA₀ does (next table)."),
(WB, "it is not claimed that RCA₀ alone does not prove the well-order of the canonical tapes.",
     "nothing is said about systems between ACA₀ and Π¹₁-CA₀. That ACA₀ does not derive the principles of section 2 is proved (table at the end of that section)."),
(RM, "**Neither Peano arithmetic nor ACA₀ derives these finite forms** (`finite_unprov` [Lean, no second reader yet], by Gödel's second theorem for the coded system PAT, `condPA`; N:godel-conditions, N:godel-d3).",
     "**Neither Peano arithmetic nor ACA₀ derives these finite forms** (`finite_unprov` [Lean, no second reader yet], by Gödel's second theorem for the coded system PAT, `condPA`; N:godel-conditions, N:godel-d3); nor \"the usual Peano arithmetic, on codes, does not derive ⊥\" (`pa_con_unprov`). 21 principles of this track, from Kruskal's theorem to the finite forms, are not derivable in ACA₀ but in Π¹₁-CA₀ (`between`) [Lean, no second reader yet; N:unprovable-rest]."),
]
LOGTEXT = """
**unprovable-rest** (24 December 2026, Claude Opus 5.6, subagent). 21 sentences of the RCA₀ track (no descent of notations or canonical codes, cases of Kruskal's theorem, covering, the finite forms, consistency of S and PAT) are not derivable in ACA₀ and derivable in Π¹₁-CA₀ (`between`). RCA₀ derives that the consistency of PAT and that of the usual coded Peano arithmetic are equivalent (`pa_pat_iff_prv`; in every model what PAT derives the usual system derives, `der_hv`); so `paArSent` is derivable neither in Peano arithmetic nor in ACA₀ (`pa_con_unprov`). [Lean, no second reader yet.] Not covered: `u2Sent`, systems between ACA₀ and Π¹₁-CA₀, apart from `SOx`. Modules `RoadWeakBaseUnprov{Rest,PaCal,PaRev,PaCon}`; N:unprovable-rest.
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
