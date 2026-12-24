# audit-combined-20: second reading of `RoadWeakBaseBat{Row,Read,Ord,Bnd,Sen,Std}` (any-base-2, commit e36a6c3)

24 December 2026, Claude (Opus 5.6), subagent. The reader is a session of the same language model as the author; this is a second reading, not an independent one. No module was changed. Row 23 of `BLOCKED-OPUS56.md` was not touched: the condition on the first row is taken as it stands.

**Result.** No error in the definitions, the theorems or the four sentences. The Lean statements say what the note and the pages say.

## 1. Weak points

1. **The page names two conditions on a base, `Base` and `IsStp` have four.** Besides "constant number of rows, not 0" and "the first row begins with 3" there are: the members of T(j) are rows for j ≥ 4, and j ↦ T(j) is a function of the model. Both are meant by "a base is given by the rows T(j)", but a reader of the sentence should be told. A text is suggested below.
2. **"The order of the tapes" is the order of the values of their sources** (`tLt`). It is not a comparison of rows. `tLt_prt` shows that the choice of the source does not matter, and over ε it is the order of the older modules, which goes through the parser (`tp_eps`). The page says this in the third row of the table only.
3. **The reader is a search below a bound.** This is said in the head of `RoadWeakBaseBatBnd`, in the author's point 1, in the footnote of the page and in ROADMAP-DETAILS. The page on Mixed does not mention a reader for other bases, so nothing is wrong there.
4. The sentences ask for the conditions at all places j. For the library only the places j ≥ 5 count. Nothing is lost: a function with the conditions at the places j ≥ 5 agrees there with a step (control 3).
5. `seg_can` and `ofSeg` are for a `Segment` of the library. `stB` takes any tape with a first row (3,…), so it covers more than the segments; the author says so.

## 2. Verdicts

| Name | Verdict |
|---|---|
| `Base` | right. T is any function of the model with the four conditions; T(j) need not be a shift of T(5) (control 4), so this is more general than `Segment` |
| `Wt`, `Wr` | right: a list whose members are pairs of a list and a number. No condition on the entries |
| `Tp`, `tLt` | right: U = prt S p for a legal p; `prt` goes through the canonical source, so these are the canonical tapes |
| `bnd`, `can_le` | right: `bnd` is a function of the model and does not mention S; the theorem is for each legal p, each S and each level k |
| `rdS` | right: the least legal source ≤ bnd \|U\| with the tape U; 0, the seed, if there is none. So its value is always legal, and `tp_iff` tests by printing again |
| `nb_all` | right: for all M, so without a bound; the levels c, c′ are free. It is B.2 (ii) of the paper proof |
| `unique_reading` | right: one step S on both sides, two levels k, l; the only hypotheses are `Leg p`, `Leg q` |
| `tp_set`, `tp_Lin`, `tp_WO` | right: `Lin` and `WO` of the model, field and order are sets of the model; `tp_WO` has KT(Σ) as its only hypothesis |
| `change` | right: for the tapes of the same two sources over S and S′ |
| `IsStp`, `st` | right: the clauses of `Base`, with "function" as "function given by a set". For a set that is no step `st` is ε (control 1), but each sentence has `IsStp X` as a premise, so it says nothing about such a set |
| `st_onto` | right: each step of the model is `st X` for a set X with `IsStp X`. The function T is one of the model (`fn`), so its graph is a set. Two sets give the same step only if they are the same function (control 2) |
| `stpLinSent`, `stpWOSent`, `stpUniSent`, `stpChgSent` | right: closed sentences with a set quantifier (two in the last one); the theorems `tru_…` turn it into "for all S : Base 𝔐", in both directions |
| `kt_stpWO_prv` | right: `ktSent` is the sentence of the earlier modules |
| `stpWOSent_nat` | right; KT(Σ) on ℕ is taken from the library |
| `prt_stB` | right: for every p, legal or not, the code of the library's `emitTape B p` |
| `ofSeg`, `ofSeg_T`, `seg_can` | right: the rows agree for j > 4, the places where `Segment` says something; `seg_can` is stated with the library's `tape T (canonical p)`, by `emit_out` |
| `badT_seg` | right: a segment, and the row number 1 of T(5) is of the form (0,·,·,3,…) |

## 3. Comparison with the paper proof

`cut` is B.1, with the bounds l < p + k + p + 1 and u < p + 1 that keep the induction Π⁰₁. `nb_all` is B.2 and B.3 in one induction on the length of the shorter tape; the hypothesis `NB S n` is what U.5 (`blocks`, through `Nk`) uses for shorter kids. `can_le` is not in the paper proof; its reason, that each kid of a canonical source occurs in the word, is `digs_occ`.

## 4. Checks

* Controls 1–4 in `scratch/Ctl.lean`, exit 0: `st` outside the steps; equal steps; conditions at j ≥ 5 are enough; a step that is no shift, with one row (3, j·j; 0) at the place j.
* Axioms of `kt_stpWO_prv`, `seg_can`, `badT_seg`: propext, Classical.choice, Quot.sound.
* Kernel replay of the six modules: all accepted (`scratch/kernel.log`).
* The proofs were read in outline, the statements word by word.

## 5. Changes made

On `lanes/main/weak-base/EXPOSITION.md` and `lanes/main/mixed/EXPOSITION.md` the daggers of these theorems are gone, and the reader is named.

## 6. Suggested text

**lanes/main/weak-base/EXPOSITION.md**, footnote of the table on bases. Old (once):

> Two conditions: their number is the same for all j and not 0, and the first row begins with 3.

New:

> The rows T(j) are given by a function of the model, that is, by a set. Two conditions: their number is the same for all j and not 0, and the first row begins with 3. Tapes over a base are ordered by the values of their sources.

**ROADMAP.md**. Old (once):

> the Lean statements have no second reader, N:any-base-2]

New:

> second reader of the Lean statements without an error, N:any-base-2, N:audit-combined-20]

**ROADMAP-DETAILS.md**. Old (once):

> [Lean, no second reader; `lanes/main/agents-2026-12-23/any-base-2/NOTE.md`]

New:

> [Lean, second reader `audit-combined-20`; `lanes/main/agents-2026-12-23/any-base-2/NOTE.md`]
