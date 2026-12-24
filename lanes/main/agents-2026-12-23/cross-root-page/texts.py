"""Old and new texts for the three CROSS-ROOT pages (N:cross-root-page).

Without arguments: checks that every old text occurs exactly once and prints the number of words before and after. Nothing is written.
`--show`: prints each old text with its new one. `--apply`: writes the pages. For the main thread only.

Two kinds of edits: (file, old, new) replaces a piece of a line. (file, L(start, print), new) replaces the whole line that begins with `start`;
`print` is the fingerprint of that line as it was read, so a line that somebody has changed since is reported and not overwritten. new = None deletes the line.

The place for lane C's result (N:idle-rows): `IDLE` below. It is empty, and then nothing shows on the page. When that note is finished, put one sentence there.
"""
import sys, hashlib, pathlib
from collections import namedtuple
R = pathlib.Path(__file__).resolve().parents[4]
L = namedtuple('L', 'start print')
EX, SH, ST = (f'lanes/main/cross-root/{n}.md' for n in ('EXPOSITION', 'START-HERE', 'STATE'))

# Place for idle-rows: one sentence, beginning with a space. State of the Lean files at 6b3287d, for whoever fills it: `OrdG` contains `OrdE` (`toG`), has a test (`inG_yes`, `inG_no`, `inG_halts`)
# and the same ranks (`ordG_ranks`); the search returns a stand-in with each yes. If `OrdG` becomes the seventh class, add a line to the ladder and to its table, too.
IDLE = ''

LADDER = '''**The ladder of the large classes.** Above `OrdA` there are three more classes:

`OrdK ⊂ OrdC ⊂ OrdA ⊂ OrdB ⊂ OrdJ ⊂ OrdE` [`OrdK.toC`, `OrdC.toA`, `OrdA.toB`, `Entry.of_ordB`, `OrdJ.toE`].

The first four inclusions are strict (last column of the table); for the last one this is not known.

- `OrdK`: the joint class, all tapes reached from the chain, and the tapes with a *further block*, similar to assembled blocks (appendix D).
- `OrdC`: also some blocks from the chain, and x·y, x^y and x^x of blocks (appendix D).
- `OrdA`: also the blocks of `OrdW`.
- `OrdB`: also every list of rows from which one call by rule 5 leads to a block, if its rows have the form of rows of blocks and its tape is valid and stable.
- `OrdJ`: also a block followed by one ε-jump.
- `OrdE`: also a block followed by a word; words are made from the steps x·y, x^y and x^x by joining them and by adding one or two closing rows. The ε-jump is x^x with one closing row.

| Class | Test for membership | Order read from the tapes | A program for names | Smallest tape known outside, but in the next class |
|---|---|---|---|---|
| `OrdK` | [`ordK_test`] | `covA`, `covE` | yes [`names_ordK`] | 7 rows [`union_c`] |
| `OrdC` | [`ordC_test`] | `covA`, `covE` | open: `NamesC` | 11 rows [`sep_spec`, `region_rows`] |
| `OrdA` | [`ordA_test`] | `covA`, `covE` | open, the same question | 7 rows, rank ω^(ω³) [`ordB_more`, `sevenT_spec`] |
| `OrdB` | [`ordB_test`] | `covE` | open, the same question | 8 rows, rank ε₀ [`far_in`, `eightT_spec`] |
| `OrdJ` | [`ordJ_test`] | `covE` | open: `NamesC` and one thing more | none is proved |
| `OrdE` | [`ordE_test`] | `covE` | open: `NamesC` and one thing more | in none of the six: 7 rows [`outT_spec`] |

*Tests* halt on ranked tapes, and are right on every tape. An *order* is here decided by a program [`covA_partrec`, `covE_partrec`] and implies the order of the ranks; in every infinite sequence of tapes of the class some tape is related to a later one [`covA_rank`, `covA_wqo`, by Gemini, second reader N:integrate-gemini-2; `covE_rank`, `covE_wqo`].
*Names:* section 7. In all six classes the ranks are exactly the ordinals below H [`ordK_ranks`, …, `ordE_ranks`]. The smallest valid tapes outside have 4 rows, for all six [`three_in`, `four_outE`]. The results on `OrdB`, `OrdJ`, `OrdE`, and `covA_partrec`, have no second reader yet.
'''

MAIN = '''- **What the main question is reduced to.** `NamesC` and `NamesA` ask the same for the tapes of `OrdC` and of `OrdA` only. Where no second reader is named, there is none yet.
  - *Equivalences.* The questions for `OrdC`, `OrdA` and `OrdB` are one question [`namesA_iff_namesC`, one step by Gemini; `namesB_iff_namesC`]. Names for `OrdE` are the same as `NamesC` and a program for certain steps to larger epsilon numbers on names [`ordE_iff`]; for `OrdJ` only the step to the next epsilon number is needed [`ordJ_iff`]. `MainQuestion` holds exactly if `NamesC` does and a program finds for each valid tape with a rank below H a *stand-in*, a tape of `OrdC` with the same rank [`More.mainQuestion_iff`]. That there is one is known [`same_rank_exists`]. So `MainQuestion` gives `NamesC`; the converse is not proved.
  - *Only other forms.* A program compares the ranks of any two of the tapes [`mainQuestion_iff_comparesOn`, `namesC_iff_comparesOn`, `namesA_iff_comparesOn`, by Gemini, second reader N:check-gemini-1]; the two comparisons given here do not do it for `OrdC` and `OrdA` [`GeminiCrossRootCompareGap.not_compareC`, `not_compareA`, by Gemini, second reader N:check-compare-gap]. Or: from a valid tape under rule 4 with a rank below H, and a name of the rank of one call fixed in advance by a computable function, a program finds a name of its rank [`mainQuestion_iff_limitStep`].
  - *The calls alone are not enough.* For a certain computable system of other objects with calls, with ranks at most ω·2 by the same five rules, no program finds names [`no_program`, `no_names`]. This does not say that the answer for tapes is no.
- **What is left.** Two things; both are open, and together they would answer the main question with yes. The theorems named under 1 are *implications*, but for [`startTab_iff`].
  1. *A computable list of blocks with a copy of themselves, for the epsilon numbers in the gap,* that is, from φ(ω,φ(ω,0)) on and below C (φ: see "Epsilon numbers"). A *starting tape* for ε_a is a block W of rank ε_d with d ≤ a < d + ε_d such that the stem, W, the row (3,4,j,j+1) and W placed over j are reached from the chain; j is the first row number after W. For every other epsilon number below H there is one, or a variant that serves as well [`starts_known`]. For each epsilon number in the gap a block reached from the chain is known [`eps_block_in_cone`, by Gemini, second reader N:eps-block-next], but not with the copy, nor with the ε-jump.
     Such a list of starting tapes gives `NamesC` and names for `OrdE` [`ordE_of_startTab`]. It is the same as `NamesC` and the existence of the tapes [`startTab_iff`]; so with `NamesC` their existence is enough for `OrdE` [`ordE_of_gap`]. For `NamesC` alone a list of blocks with their ε-jump is enough [`namesC_of_phiOmTop_gap`, by Gemini, second reader N:integrate-gemini-4].
  2. *Stand-ins for all tapes,* found by a program. Known are single cases outside `OrdE`: 23 tapes with 7 rows have the rank of a given tape in `OrdE` [`StandIns.same_rank`, `same_rank_square`].''' + IDLE

T = [
(EX, "State of 23 December 2026. The reader", "State of 24 December 2026. The reader"),
(EX, " On the larger class `OrdA` there is a decidable relation of this kind, too: it implies the order of the ranks, and in every infinite sequence of tapes some tape is covered by a later one [`GeminiCrossRootRowOrderMonotone.covA_rank`, `covA_wqo`, by Gemini, second reader N:integrate-gemini-2]. Whether there, too, tapes of equal rank cover each other is not stated. Such a relation exists on two larger classes, `OrdB` and `OrdE`, too [`covE_rank`, `covE_wqo`, no second reader yet]: a word of steps after a block is compared as in Higman's lemma.",
     " For larger classes see the end of this section."),
(EX, " Of some tapes outside the rank is known: one with 7 rows has the rank ω^(ω³) [`sevenT_spec`], one with 13 rows, a call of a tape of `OrdW`, the rank ε_(C+2) [`farQ_spec`].",
     ""),
(EX, "\n## 5. Computing with names\n", "\n" + LADDER + "\n## 5. Computing with names\n"),
(EX, L("- **Tapes outside the classes.**", "c2489d5d"),
     "- **Tapes outside the classes.** Of the valid tapes with four rows, 4 are known to be outside `OrdA`, and for 14 no proof puts them inside [`fourExact_iff`]. Statements: `FourExact`, `SearchEnds`."),
(EX, L("- **The largest classes.**", "57f1d028"), MAIN),
(EX, L("**Classes with names.** `OrdK` is the joint class", "e7ac9959"), None),
(EX, "; those of `OrdA` are again exactly the ordinals below H [`ordA_ranks`].", "."),
(EX, L("- **The class `RestK`** of certain tapes", "2d396c01"), None),
(EX, "compared for two tapes of `OrdP`, for two tapes that the program for names answers (all of `OrdK`), and for one of each kind if a tape that is both has its rank between theirs; not for all pairs |", "compared for many pairs, not for all (appendix D) |"),
(EX, L("- A search with a number k answers yes, no, or", "6568d24a"), None),
(EX, L("- `Plain.ClassP` repeats the definition", "62ee15f9"),
     "- The definition as worded agrees with the library, and the same results hold in the terms of section 1 [`Plain.classP_iff`, `Plain.classP_answer`, `Plain.classP_right`, `Plain.classP_compare`]."),
(EX, L("- `Plain.ClassK` repeats the definition", "a24a6f12"),
     "- The definition as worded agrees with the library, and the same results hold in the terms of section 1 [`Plain.classK_iff`, `Plain.classK_answer`, `Plain.classK_right`, `Plain.classK_compare`]; the names for different k may differ."),
(EX, " On a valid tape with a rank a search decides whether the tape is in `OrdP` [`ordP_ends`]; no bound for it is computed.", ""),
(EX, " A search decides on valid tapes with a rank whether the tape is in the class; on every tape its answers are right [`Plain.classC_search`].", ""),
(EX, ", and its ranks are those of `OrdK` [`ordC_ranks`]. It is defined like `OrdK`, with more blocks: all those", ". It is defined like `OrdK`, with more blocks: all those"),
(EX, " That programs are not given, that no bound is known, and the entries \"not proved\" have of course no theorem.", ""),
(EX, L("**The blocks of the classes in the table of section 4.**", "0a2c366c"), None),
(EX, "**The class `OrdA`** is defined like `OrdC`, but the blocks from which x·y, x^y and x^x are formed can also be those of `OrdW`.", "**The class `OrdA`.**"),
(EX, "The programs for `OrdW` are first defined by a search through all trees below a bound, which is of no practical use. The program `rdF` finds the same answer from the rows [`rdF_eq`]", "The program `rdF` reads the trees from the rows [`rdF_eq`]"),
(EX, " That one of these cases holds for all pairs of tapes of `OrdC` is not proved.",
     " Not all pairs of tapes of `OrdC` are of this kind [`GeminiCrossRootCompareGap.not_compareC`, by Gemini, second reader N:check-compare-gap]."),
(EX, " Its membership is decided on valid tapes with a rank [`decOrdA`]. One tape", " One tape"),
(EX, " No program is given that names all its tapes.\n", "\n"),
(EX, L("- **Epsilon numbers.**", "be6b616f"),
     "- **Epsilon numbers.** Those from ε_(ε₀) on and below C are not ranks of the recursive class, nor of `OrdW` [`class_ranks`, `gap_core`]. They are ranks of valid tapes [`named_iff`]. Let φ(1,a) = ε_a, let φ(n+1,·) list the fixed points of φ(n,·), and φ(ω,·) the common fixed points of all φ(n,·) with n finite. For the epsilon numbers below φ(ω,φ(ω,0)), and for those from C on and below H, a program lists blocks in the sense of appendix E after which the ε-jump can be used as well [`tabTrans_spec`, by Gemini, second reader N:integrate-gemini-4]."),
(SH, "State of 23 December 2026.", "State of 24 December 2026."),
(SH, L("- Is there a program that compares the ranks of all pairs", "e9bca113"),
     "- The same question for single classes: known for `OrdK`, open for `OrdC` and the classes above it. Table: end of section 4 of the exposition. Section 7 there names two things that together would answer the main question with yes."),
(SH, L("- Some valid tapes with four rows are known", "192a33ad"),
     "- Which small tapes are outside all these classes? Four with four rows are, for example `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3`; they have rank 0 (`GeminiCrossRootFourRanked.out4_rank_zero`, by Gemini, second reader N:check-gemini-1)."),
(ST, "and membership in `OrdK`, `OrdC`, `OrdW` and `OrdA` has a partial recursive test that halts on every valid tape with a rank (`ordK_test`, `ordC_test`, `ordW_test`, `ordA_test`);",
     "and membership in `OrdW` and in each class of the ladder `OrdK ⊂ OrdC ⊂ OrdA ⊂ OrdB ⊂ OrdJ ⊂ OrdE` has a partial recursive test that halts on every valid tape with a rank (`ordW_test`, `ordK_test`, …, `ordE_test`; the ladder with tests, orders, names and tapes outside: end of section 4 of the exposition);"),
(ST, L("- it does not halt on all pairs of `OrdC` or `OrdA`", "170e8a8a"),
     "- it does not halt on all pairs of `OrdC` or `OrdA` (`GeminiCrossRootCompareGap.not_compareA`, second reader N:check-compare-gap); what `MainQuestion` is reduced to, with all equivalences and implications: section 7 of the exposition; a further operation on blocks needs one lemma, `OpOk` (`names_with_iff`);"),
(ST, L("- there are valid tapes with a known rank outside `OrdA`", "ad5135d1"),
     "- calls lead out of `OrdA` (`call_out`, `farQ_spec`); for `OrdE` this is open: all calls of a block that ends with a self-power or a closing row stay inside (`last_calls`, no second reader yet), and a candidate has 24 rows (`insT_spec`) [Lean]."),
(ST, L("- Not reached: a program from every tape of `OrdC` or `OrdA` to a name;", "c15a6358"), None),
(ST, L("- on the way through a table it needs a program", "1896dfb0"),
     "- Not reached: `NamesC`, and a program that finds a stand-in for every tape; see \"What is left\" in section 7 of the exposition. One computable table of starting tapes for the epsilon numbers in [φ(ω,φ(ω,0)), C) gives `NamesC` and names for `OrdE` (`ordE_of_startTab`, no second reader yet); outside this gap a table is known (`tabTrans_spec`, by Gemini, second reader N:integrate-gemini-4)."),
(ST, L("- the remaining epsilon numbers below C in the table", "f2d0464e"), "- ω^x on all names;"),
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
