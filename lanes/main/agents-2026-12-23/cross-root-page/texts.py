"""Old and new texts for the three CROSS-ROOT pages (N:cross-root-page).

Without arguments: checks that every old text occurs exactly once and prints the number of words before and after. Nothing is written.
`--show`: prints each old text with its new one. `--apply`: writes the pages. For the main thread only.

Two kinds of edits: (file, old, new) replaces a piece of a line. (file, L(start, print), new) replaces the whole line that begins with `start`;
`print` is the fingerprint of that line as it was read, so a line that somebody has changed since is reported and not overwritten. new = None deletes the line.
"""
import sys, hashlib, pathlib
from collections import namedtuple
R = pathlib.Path(__file__).resolve().parents[4]
L = namedtuple('L', 'start print')
EX, SH, ST = (f'lanes/main/cross-root/{n}.md' for n in ('EXPOSITION', 'START-HERE', 'STATE'))

LADDER = '''**The ladder of the large classes.** Above `OrdA` there are three more classes. Each class in this row contains the one before it:

`OrdK ⊂ OrdC ⊂ OrdA ⊂ OrdB ⊂ OrdJ ⊂ OrdE` [`OrdK.toC`, `OrdC.toA`, `OrdA.toB`, `Entry.of_ordB`, `OrdJ.toE`].

- `OrdK`: the joint class, all tapes reached from the chain, and the tapes with a *further block*, similar to assembled blocks (appendix D).
- `OrdC`: in addition x·y, x^y and x^x may be applied to blocks, and some blocks from the chain are added (appendix D).
- `OrdA`: in addition one may start from the blocks of `OrdW`.
- `OrdB`: in addition a list of rows is a block if it passes a certain test and one call by rule 5 leads from it to a block.
- `OrdJ`: in addition a block followed by one ε-jump is a block.
- `OrdE`: in addition a block followed by a word is a block; words are made from the steps x·y, x^y and x^x by joining them and by adding one or two closing rows. The ε-jump is x^x with one closing row.

| Class | Test for membership | Order read from the tapes | A program for names | A tape outside, but in the next class |
|---|---|---|---|---|
| `OrdK` | [`ordK_test`] | `covA`, `covE` | yes [`names_ordK`] | 7 rows [`union_c`] |
| `OrdC` | [`ordC_test`] | `covA`, `covE` | open: `NamesC` | 11 rows [`sep_spec`, `region_rows`] |
| `OrdA` | [`ordA_test`] | `covA`, `covE` | open, the same question [`namesA_iff_namesC`] | 7 rows, rank ω^(ω³) [`ordB_more`, `sevenT_spec`] |
| `OrdB` | [`ordB_test`] | `covE` | open, the same question [`namesB_iff_namesC`] | 8 rows, rank ε₀ [`far_in`, `eightT_spec`] |
| `OrdJ` | [`ordJ_test`] | `covE` | open: `NamesC` and one thing more [`ordJ_iff`] | none is proved |
| `OrdE` | [`ordE_test`] | `covE` | open: `NamesC` and one thing more [`ordE_iff`] | in none of the six: 7 rows [`outT_spec`] |

*Tests* halt on every valid tape with a rank, and their answers are right on every tape. An *order* is a decidable relation that implies the order of the ranks, and in every infinite sequence of tapes of the class some tape is related to a later one [`covA_rank`, `covA_wqo`, by Gemini, second reader N:integrate-gemini-2; `covE_rank`, `covE_wqo`].
In all six classes the ranks are exactly the ordinals below H [`ordK_ranks`, …, `ordE_ranks`]: a larger class has more tapes, not more ranks. The smallest valid tapes outside have 4 rows, for all six [`three_in`, `four_outE`]. What concerns `OrdB`, `OrdJ`, `OrdE`, and [`namesA_iff_namesC`] (one step by Gemini), has no second reader yet.
'''

MAIN = '''- **What the main question is reduced to.** `NamesC` and `NamesA` ask the same for the tapes of `OrdC` and of `OrdA` only. Where no second reader is named, there is none yet.
  - *Implications.* `MainQuestion` gives `NamesA`, and this gives `NamesC` [`main_namesA`, `namesA_namesC`]. A program that lists, for all epsilon numbers from φ(ω,0) on and below C, blocks after which the ε-jump can be used, would give `NamesC` [`namesC_of_phiOm_gap`, by Gemini, second reader N:integrate-gemini-1]; the converse is not proved.
  - *Equivalences.* The questions for `OrdC`, `OrdA` and `OrdB` are one question [`namesA_iff_namesC`, `namesB_iff_namesC`]. For `OrdE` one needs `NamesC` and a program for certain steps to larger epsilon numbers on names [`ordE_iff`], for `OrdJ` only the next epsilon number [`ordJ_iff`]. `MainQuestion` holds exactly if `NamesC` does and a program finds for each valid tape with a rank below H a tape of `OrdC` with the same rank [`More.mainQuestion_iff`]; that there is one is known [`same_rank_exists`].
  - *Only other forms of the question.* A program compares the ranks of any two tapes in question [`mainQuestion_iff_comparesOn`, `namesC_iff_comparesOn`, `namesA_iff_comparesOn`, by Gemini, second reader N:check-gemini-1]. Or: from a valid tape under rule 4 with a rank below H, and a name of the rank of one of its calls, a program finds a name of its rank; which call may be fixed by any computable function [`mainQuestion_iff_limitStep`].
  - *The calls alone are not enough.* For a certain computable system of other objects with calls, with ranks at most ω·2 by the same five rules, no program finds names [`no_program`, `no_names`]. So a program has to use the rows. This does not say that the answer for tapes is no.'''

T = [
(EX, "State of 23 December 2026. The reader", "State of 24 December 2026. The reader"),
(EX, " On the larger class `OrdA` there is a decidable relation of this kind, too: it implies the order of the ranks, and in every infinite sequence of tapes some tape is covered by a later one [`GeminiCrossRootRowOrderMonotone.covA_rank`, `covA_wqo`, by Gemini, second reader N:integrate-gemini-2]. Whether there, too, tapes of equal rank cover each other is not stated. Such a relation exists on two larger classes, `OrdB` and `OrdE`, too [`covE_rank`, `covE_wqo`, no second reader yet]: a word of steps after a block is compared as in Higman's lemma.",
     " For the larger classes see the end of this section; that tapes of equal rank cover each other is not stated there."),
(EX, "Of some tapes outside the rank is known: one with 7 rows has the rank ω^(ω³) [`sevenT_spec`], one with 13 rows, a call of a tape of `OrdW`, the rank ε_(C+2) [`farQ_spec`].",
     "One with 13 rows, a call of a tape of `OrdW`, has the rank ε_(C+2) [`farQ_spec`]."),
(EX, "\n## 5. Computing with names\n", "\n" + LADDER + "\n## 5. Computing with names\n"),
(EX, L("- **Tapes outside the classes.**", "c2489d5d"),
     "- **Tapes outside the classes.** Which small tapes lie outside? Of the valid tapes with four rows, 4 are known to be outside `OrdA`, and for 14 no proof puts them inside [`fourExact_iff`]. Statements: `FourExact`, `SearchEnds`. Of the tapes with 7 rows outside `OrdE`, 23 are proved to have the rank of a tape in `OrdE` [`same_rank`, `same_rank_square`, no second reader yet]."),
(EX, L("- **The largest classes.**", "57f1d028"), MAIN),
(EX, L("**Classes with names.** `OrdK` is the joint class", "e7ac9959"), None),
(EX, "; those of `OrdA` are again exactly the ordinals below H [`ordA_ranks`].", "."),
(EX, L("- **The class `RestK`** of certain tapes", "2d396c01"),
     "- **The class `RestK`** of certain tapes that end with a row as in rule 4 is decided [`GeminiCrossRootRestDecided.restDecided`, by Gemini, second reader N:integrate-gemini-1]; no bound for the running time is known."),
(EX, " That one of these cases holds for all pairs of tapes of `OrdC` is not proved.",
     " Not all pairs of tapes of `OrdC` are of this kind [`GeminiCrossRootCompareGap.not_compareC`, by Gemini, second reader N:check-compare-gap]."),
(EX, " Its membership is decided on valid tapes with a rank [`decOrdA`]. One tape", " One tape"),
(EX, " No program is given that names all its tapes.\n", "\n"),
(EX, " [`phiOmTab_spec`, by Gemini, second reader N:integrate-gemini-1; below ζ_ω before that `zetaTab_spec`, `zetaOmTab_spec`]. For the epsilon numbers from φ(ω,0) on and below C no such program is known in which the ε-jump of the block can be used as well; with one `NamesC` and `NamesA` would hold [`namesC_of_phiOm_gap`, by Gemini, second reader N:integrate-gemini-1; `namesA_of_phiOm_gap`].",
     " [`phiOmTab_spec`, by Gemini, second reader N:integrate-gemini-1]. From φ(ω,0) on and below C no such program is known in which the ε-jump of the block can be used as well; one would give `NamesC` (above)."),
(SH, "State of 23 December 2026.", "State of 24 December 2026."),
(SH, L("- Is there a program that compares the ranks of all pairs", "e9bca113"),
     "- The same question for single classes: known for `OrdK`, open for `OrdC` and the classes above it. The end of section 4 of the exposition has a table, and section 7 says which of these questions are equivalent."),
(SH, L("- Some valid tapes with four rows are known", "192a33ad"),
     "- Which small tapes are outside all these classes? Four with four rows are, for example `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3`; they have rank 0."),
(ST, "and membership in `OrdK`, `OrdC`, `OrdW` and `OrdA` has a partial recursive test that halts on every valid tape with a rank (`ordK_test`, `ordC_test`, `ordW_test`, `ordA_test`);",
     "and membership in `OrdW` and in each class of the ladder `OrdK ⊂ OrdC ⊂ OrdA ⊂ OrdB ⊂ OrdJ ⊂ OrdE` has a partial recursive test that halts on every valid tape with a rank (`ordW_test`, `ordK_test`, …, `ordE_test`; the ladder with tests, orders, names and tapes outside: end of section 4 of the exposition);"),
(ST, L("- it does not halt on all pairs of `OrdC` or `OrdA`", "170e8a8a"),
     "- it does not halt on all pairs of `OrdC` or `OrdA` (`GeminiCrossRootCompareGap.not_compareA`, second reader N:check-compare-gap); what `MainQuestion` is reduced to, with all equivalences and implications: section 7 of the exposition; a further operation on blocks needs one lemma, `OpOk` (`names_with_iff`);"),
(ST, L("- there are valid tapes with a known rank outside `OrdA`", "ad5135d1"),
     "- calls lead out of `OrdA` (`call_out`, `farQ_spec`); for `OrdE` this is open: all calls of a block that ends with a self-power or a closing row stay inside (`last_calls`, no second reader yet), and a candidate has 24 rows (`insT_spec`) [Lean]."),
(ST, L("- Not reached: a program from every tape of `OrdC` or `OrdA` to a name;", "c15a6358"), None),
(ST, L("- on the way through a table it needs a program", "442a0575"),
     "- Not reached: `NamesC`. On the way through a table a program is missing that lists blocks, with the ε-jump in the cone, for the epsilon numbers from φ(ω,0) on and below C (`namesC_of_phiOm_gap`; the blocks exist, `eps_block_in_cone`; below φ(ω,0): `tabPhiOm_spec`; both by Gemini, second reader N:integrate-gemini-1)."),
(ST, L("- the remaining epsilon numbers below C in the table", "1460bdf4"), None),
(ST, "beyond the class `OrdE` (on `OrdE`, which contains `OrdB`: `covE_wqo`, `covE_rank`, with a general condition for further operations, `WqoE.Mon` [Lean, N:wqo-larger, no second reader yet]; on `OrdA`: `covA_wqo`, `covA_rank`, an embedding of the trees that a parser reads from the tapes [Lean, by Gemini, second reader N:integrate-gemini-2]; on `OrdP` and `OrdW`: `covP_wqo`, `covW_wqo`; on `OrdP` one relation contains both, `covL_joins` [Lean])",
     "beyond the class `OrdE` (`covE_wqo`; a general condition for further operations: `WqoE.Mon` [Lean, N:wqo-larger, no second reader yet])"),
]

def line(s, start): return [l for l in s.split('\n') if l.startswith(start)]
def mark(l): return hashlib.sha256(l.encode()).hexdigest()[:8]
if __name__ == '__main__':
    a = sys.argv[1:]; S, bad = {}, 0
    for f, o, n in T:
        s = S.setdefault(f, (R/f).read_text())
        if isinstance(o, L):
            m = line(s, o.start)
            if len(m) != 1: bad += 1; print('BAD', f, len(m), repr(o.start)); continue
            if mark(m[0]) != o.print: bad += 1; print('CHANGED', f, repr(o.start), mark(m[0]), 'expected', o.print)
            o = m[0]
            if n is None: o, n = o+'\n', ''
        if s.count(o) != 1: bad += 1; print('BAD', f, s.count(o), repr(o[:90])); continue
        if '--show' in a: print(f'=== {f}\n--- old\n{o}\n--- new\n{n}\n')
        S[f] = s.replace(o, n)
    print('texts', len(T), 'bad', bad)
    for f, s in S.items(): print(f, 'words', len((R/f).read_text().split()), '->', len(s.split()))
    if '--apply' in a and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
