# CROSS-ROOT: which small valid tapes do the classes cover? (census, 23 December 2026)

Modules `RoadCrossRootOpsCount{,Four,Nf}.lean` (new; nothing else changed), namespace `Calc.Gen.Count`, and `Calc.Gen.Wide` for `Nf`. Grades: [Lean] theorem, [computation] a program without a proof.
**This describes. It proves no rank of an uncovered tape, and CROSS-ROOT stays open.**

## 1. Normal terms are decided [Lean] (`OpsCountNf`)
- **`nfT_iff`, `nfA_iff`**: for every term and atom, `nfT t = true ↔ t.Nf`, `nfA a = true ↔ a.Nf`. No hypothesis. Instances `Decidable t.Nf`, `Decidable a.Nf`.
- **`image_dec`**: `(∃ B : Bl, B.ex = some t) ↔ (nfT t && attT t) = true`. So the image in `image_iff` is a decision, also as an instance.
- `mkM_iff` is `mkM_spec` without its hypothesis `C ≤ q`, which `Nf` does not demand. `okQ_iff`: when the coefficient is itself the first point.
- `wide_ordK` was not needed any more: `rankW_ordK` of `wide-class` is that statement.

## 2. All valid tapes, listed [Lean] (`OpsCount`)
- **`tapes_iff`**: `P ∈ tapes k ↔ Valid P ∧ P.length = k+2`. No tape stands twice in the list (`tapes_nodup`), so its length is the number of these tapes: 1, 7, 112, 4032, 318528 for two to six rows (`valid_ncard`, `valid_counts` in `OpsCountOnce`, audit 12; `count5` alone is the length of the list). 112 and 4032 together are the 4144 of `plain-rank`.
- `leafCS_eq`: a leaf test for `OrdC` that looks at the shape of a cut before its parts; equal to `leafC`. The old test reads all first parts, which made a no exponential in the number of rows.
- `walk_in`: a tape whose unary calls lead to the base is in `OrdZ`.

## 3. Up to four rows [Lean] (`OpsCountFour`)
- **`three_in`**: every valid tape with at most three rows is in `OrdZ`, so in all larger classes.
- **`four_out`**: four valid tapes with four rows are not in `OrdA`, so in none of `OrdZ`, `OrdP`, `OrdK`, `OrdC`, `OrdW`: over the base `(0,1,2)(0,1,2,3)` the third row
  `(1,3,4)`, `(0,1,3,4)`, `(2,3,4)` or `(1,2,3,4)`, then `(0,1,2,3,4,5)/3`. **`least_out`**: four is the least number of rows outside.
- **`four_rows`**: every valid tape with four rows is in `OrdZ`, or one of these four, or one of 14 listed ones. Of the 14, six (`long4`) reach the base after 6075 to 6570 calls [computation], so they are in `OrdZ` too; the kernel was not asked, since about 300 calls
  cost it 20 s. For eight (`open4`) no end was found. So the list of the four is complete up to these eight.

## 4. The counts [computation]
"Covered": in `OrdC`. "Outside": a finished search says no for `OrdC`. "Limit, not known": the calls end at a tape with a limit call, and the search ran out of its budget. "Chain, not finished": the unary calls did not end within the budget.

| rows | valid tapes | covered | outside | limit, not known | chain, not finished |
|---|---|---|---|---|---|
| 2, 3 | 1, 7 | 1, 7 [Lean] | 0 [Lean] | 0 | 0 |
| 4 | 112 | 100 (94 [Lean]) | 4 [Lean] | 0 | 8 |
| 5 | 4032 | 2996 (74.3 %) | 405 (10.0 %) | 5 | 626 (15.5 %) |
| 6 | 318528 | 198732 (62.4 %) | 44699 (14.0 %) | 5226 (1.6 %) | 69871 (21.9 %) |

**With the theorem of the note `outside`** (applied by a program), covered / outside / not known: 2996 / 417 / 619 with five rows, 198732 / 49575 / 70221 with six. With the wider test of the note `outside-2`: five rows the same, 198732 / 50490 / 69306 with six. All other numbers in sections 4 to 6 are the state before it.

By class, yes / no / not known:

| rows | recursive | OrdZ | OrdP | OrdK and OrdC |
|---|---|---|---|---|
| 4 | 0 / 112 / 0 | 100 / 4 / 8 | 100 / 4 / 8 | 100 / 4 / 8 |
| 5 | 0 / 4032 / 0 | 2994 / 407 / 631 | 2994 / 407 / 631 | 2996 / 405 / 631 |
| 6 | 2 / 318526 / 0 | 198575 / 44855 / 75098 | 198575 / 44850 / 75103 | 198732 / 44699 / 75097 |

- Up to six rows no tape was found in `OrdP` and not in `OrdZ`, and none in `OrdC` and not in `OrdK`. The least tapes in `OrdK` and not in `OrdP` have five rows, two of them: `(0,1,2,3,4)/2 (0,1,3,4,5)/2 (3,5,6)` and `(0,1,2,3,4)/2 (2,3,4,5) (3,5,6)` after the base.
  The two recursive ones with six rows are the tape of `ε₀` and one that calls it.
- **Rank by the rules.** Covered tapes have a rank: a class member is ranked (`OrdC.low` [Lean]); that these tapes are members is the computation. For all others: not known. "Outside" is no statement on a rank.
- **Which part is a theorem.** The tests for the leaves and the search (`askB_in`, `askB_cls`) are proved, and a finished answer needs no `Ranked P`. The census ran a copy of the search with a table (`clo`), and C++ programs for the chains; these are not proved.
  An "outside" comes from `clo` alone, on the tape itself, and only from a finished search. A "covered" whose calls lead to the base (2776 tapes with five rows, 182721 with six) comes from the C++ chain alone; the other covered ones (220 and 16011) from `clo`, mostly asked at the end of the C++ chain. A cut-off gives "not known" and never "outside".
  Compared: chains with the Lean function `childOf` on all 4032 tapes with five rows (at most 300 calls and 60 rows; end, number of calls, end tape): 0 different. `clo` with `askB`/`wide`/`inP`/`inK`: 1712 answers, 0 different: 428 tapes with 3 to 6 rows, four classes each, all with at most 20 calls, and with a new table for each tape (the census kept one table for many tapes). `clo` can answer where `askB` never does, since it uses a yes behind an unfinished search; why it cannot give the opposite answer, and a random sample through the Lean functions: note `audit-12`.
- Budgets. Chains: 10^7 calls and 200000 rows for five rows, 10^6 and 20000 for six. Of the eight open tapes with four rows, five make 10^9 calls and stay below 63544 rows; three pass 3·10^7 rows within 9000 calls. Longest finished chain found: 6258562 calls (five rows).
  Search: tapes to 16 rows and depth 20 for six rows, more for five.

## 5. The tapes outside, by shape [computation]
Covered / outside / limit not known / chain not finished, by the third row:

| third row | 4 rows | 5 rows | 6 rows |
|---|---|---|---|
| `(0,3,4)` | 16/0/0/0 | 501/25/0/50 | 32972/3796/270/8466 |
| `(0,2,3,4)` | 16/0/0/0 | 528/30/0/18 | 37434/4733/429/2908 |
| `(0,1,2,3,4)/2` | 15/0/0/1 | 433/60/2/81 | 27855/7802/1271/8576 |
| `(0,1,3,4)` | 13/1/0/2 | 366/60/1/149 | 23467/5673/484/15880 |
| `(1,3,4)` | 15/1/0/0 | 423/63/1/89 | 26639/5701/758/12406 |
| `(2,3,4)` | 10/1/0/5 | 274/82/0/220 | 17867/8153/995/18489 |
| `(1,2,3,4)` | 15/1/0/0 | 471/85/1/19 | 32498/8841/1019/3146 |

- **All outside tapes of this table end their unary calls at a tape with a limit call** (the ones added by the theorem need not: for many of them no end is known), so with a last row `(0,1,2,a,..)/3`. Of the 405 with five rows, 181 have such a last row themselves (of 224 tapes with such a last row), the other 224 call one after some steps. They lead to 264 different ends; 84 lead to
  one of the four of section 3.
- By the first four rows, for five and six rows: no covered tape was found over one of the four outside tapes (144 and 11376 tapes) or over one of the eight open ones (288 and 22752). So all covered ones begin with one of the 100 covered tapes with four rows. For the four outside ones this is a theorem since 07:08 (`four_stay`, note `outside`); for the eight open ones it is an observation.
  For five rows the same is false: 69 covered tapes with six rows begin with an outside tape with five.
- Outside tapes also begin with covered ones: 237 of 405, and 32424 of 44699.
- Tables by third and fourth row: `scratch/shape5.txt`, `scratch/shape6.txt`.

## 6. The largest class
`OrdA` contains `OrdC` and `OrdW`. The tapes outside `OrdC` were asked again with its test: the four with four rows are outside `OrdA` [Lean]; of the 405 with five rows 400 are outside, for 5 the search did not finish within 60 rows and depth 400 (two of the 5 begin with a tape of `out4`, so they are outside too; 3 stay without an answer for `OrdA`);
all 44699 with six rows are outside [computation]. So up to six rows no tape was found in `OrdA` and not in `OrdC`. For the unfinished chains the search for `OrdA` was not run; for the other classes it was run to 12 rows and depth 6 at six rows, 14 and 12 at five, and never said yes.

**Added later:** by the theorem of the note `outside`, 12 of the five-row and 4876 of the six-row tapes counted here as not known are outside. The tables above are the state before it.

## Not covered
- The eight tapes with four rows without an answer, and the last two columns above. The search for more is a matter of budget only if their chains end at all, which is not known.
- `OrdW` was not counted by itself.
- No rank of an outside or unfinished tape; several of these kinds are on the list of blocked targets.

## Files and checks
- `scratch/sim.cpp` (plain), `fast.cpp` (same, flat arrays), `orb.cpp` (with a table of tapes met); `Classify.lean` (classes; `cl.sh`), `ClassA.lean` (`OrdA`), `Cross.lean`, `Chains.lean` (comparisons), `shape.py` (tables). Lists for four and five rows: `k4.txt`, `k5.all`. The lists for six rows (500 MB) are not committed; `six.sh`, `six2.sh`, `six3.sh` make them again.
- An error found on the way: the first versions of `fast` and `orb` kept the step of a row in 8 bits and went wrong when a step passed 255. All numbers above are from the corrected programs. Agreement with `sim` after the correction: all tapes with four rows (20000 calls, 3000 rows) and five rows (8000, 1500).
- Build and axioms: `scratch/build-summary.log`. 212 constants, at most `propext`, `Classical.choice`, `Quot.sound`. `OpsCountFour` takes about 31 s and 2.7 GB.
