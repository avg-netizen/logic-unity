# CROSS-ROOT, twelfth audit: census, outside beginnings, lower bound

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-12`. Read: commits bb9aad6 (`census`), a44ad2c (`outside`), d66f4da (`lower-bound`, statements only).
**Result.** No statement of the three commits is empty or false. No number of the census was found wrong. One gap between text and Lean was closed (no tape twice in the list), and some sentences said more, or something else, than what was done; they are corrected. **CROSS-ROOT stays open.**

## 1. Sentences corrected
| Where | What it said | What is so |
|---|---|---|
| census, LOG: "4032 with five" as [Lean] | a number of tapes | `count5` is the length of a list; that no tape stands twice was proved for four rows only. Now for every number of rows, and six rows too: `RoadCrossRootOpsCountOnce` (`tapes_nodup`, `valid_ncard`, `valid_counts`) |
| census, "All outside tapes end their unary calls at a tape with a limit call" | all | those of the first table. Of the ones added by the theorem 10 (five rows) and 2592 (six rows) have calls whose end is not known |
| census, comparison of `clo` with the proved search | "1712 answers on tapes with 3 to 6 rows" | 428 tapes, four classes each; all with at most 20 calls, and with an empty table at each start, where the census kept one table for many tapes. So the table was hardly tested. See 3 |
| census, `OrdA` | 5 of the 405 without an answer | two of the five begin with a tape of `out4`, so they are outside `OrdA` by `four_stay`; 3 are left |
| census, table | old numbers, the new ones only in the note `outside` | the new ones stand below the table |
| notes `new-saving`, `short-in-ordz` (additions of d66f4da); LOG, lower bound | bounds for "ends that are flat", "every tape one call away" | also needed: the start is valid and stable without its last row, and for `one_exact` it has the rank |

## 2. The Lean statements
- **`tapes_iff`**: both directions, for every `k`; no hypothesis. Every valid tape is in the list, and once (now). `Valid` contains the two base rows, so `k+2` loses nothing: a valid tape has at least two rows (`Valid.base_len`).
- `three_in`, `four_out`, `least_out`, `four_rows`: as the texts say. `four_rows` is an "or" with three cases; for the 14 listed tapes it says nothing, not that they are not in `OrdZ`.
- **`stays_out`, `four_stay`, `outFour_out`**: `P` need not be valid; for a tape that is not valid the statement is trivial, since classes contain valid tapes only. It is not empty: 144 valid tapes with five rows begin with one of the four. 312 tapes with five rows also pass `stays` themselves.
- `loose_spec`: all its parts are in the statement, as the text says.
- `nfT_iff`, `image_dec`: no hypothesis; the test file has terms with both answers.

## 3. The line between Lean and computation
- **What "outside" means.** Only a finished search gives it: every branch ended with no. A cut (depth, rows, number of calls) gives "not known", in the table search and in the proved one (`askB` has three answers). So a budget can make "not known" larger, never "outside" or "covered".
- **"Not known" is one word for two things**: calls whose end was not found (626 and 69871), and calls that end at a limit tape where the search ran out (5 and 5226). For the second kind a larger depth does help sometimes: in the sample two such six-row tapes get "outside `OrdA`" from the proved search at depth 40 and 320 (both are also among those that the theorem moves), and one covered five-row tape has a derivation of depth 704. For the first kind nothing is known.
- **Can the copy with the table differ from the Lean functions?** Yes in one way: it can answer where `askB` never does. It uses a yes of one branch although another branch before it did not finish; `askB` stops there. The opposite answer is not possible [hand proof, by induction on the run]:
  the table takes only finished answers, and holds the class number and the whole tape as key. A yes is stored for a valid tape that passes the leaf test, or by a rule of `Cls` from parts with a yes. A no is stored only if no rule applies, or for each rule that applies one part has a no;
  then the tape is not in `Cls`, as in `askB_cls`. So: yes implies `Cls`, no implies not `Cls`, whatever was in the table before. The leaf tests are the proved ones (`leafR_eq`, `leafPR_eq`, `leafKR_eq`, `leafCS_eq`, `leafAS_eq`); the recursive class is asked by `Tool.in_iff`.
- **What rests on C++ alone**: the 2776 (five rows) and 182721 (six rows) covered tapes whose calls lead to the base. No "outside" rests on it: the table search follows the calls itself, with `childOf`.

## 4. Repeated
- **Validity.** `scratch/enum.py`, written from the text of `RowAt` and `Valid` only (tries all lists of numbers and all steps): 1, 7, 112, 4032, 318528 tapes with two to six rows. As sets they are the tapes of the census files for four, five and six rows, none missing, none twice.
- **The tables** from the class files (`scratch/update.py`, `facts.py`): all totals, the 12 and 4876 tapes that the theorem moves (2 of the 12 and 2284 of the 4876 had calls with a known end), 417 / 619 and 49575 / 70221, the 312 / 79 / 14 of the note `outside`
  (9 of the 14 begin with a tape of `out4`), 181 of 224, 264 ends, 84, 237, 32424, 69 = 19+20+30, 6258562.
- **All covered tapes with five rows** (`scratch/Full5.lean`), with functions of the library only: 2980 of the 2996 are confirmed, 2761 by `Count.walk` to the base, 219 by `walk` to the end of the calls and `askB leafCS` there. One more, `(0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (0,1,4,5,6)/2`, needs depth 704, more than was
  given; a derivation by the rules was found with a table (`One.lean`, `One.log`; not a proved function). The other 15 have more than 40000 calls or an end too long for the file, and rest on the census programs.
- **The outside tapes with five rows**: `pass5.txt` of `outside` has the answer no of the proved search for `OrdA` for 378 of the 405; with `outFour_out` it is 389.
- The six tapes of `long4` reach the base within 7000 calls and not within 6000, by the proved `walk`, run as a program (`Few.lean`).
- **A random sample** (uniform, without repetition, seed 20261223): 400 of the 4032 tapes with five rows and 400 of the 318528 with six. Each through `Sample.lean`, functions of the library only, no table, no program outside Lean, 20 s for a tape, 5 s if it is open in the census.

  | Lean functions / census | five rows | six rows |
  |---|---|---|
  | in / in | 290 | 245 |
  | outside / outside | 37 | 56 |
  | outside by the theorem or by a deeper search / not known | 2 | 8 |
  | no answer in time / in (more than 40000 calls) | 3 | 1 |
  | no answer in time / not known | 68 | 90 |
  | **opposite answers** | **0** | **0** |

  What this can show: with 301 decided tapes with six rows and no opposite answer, the share of wrong ones among all decided is below 1 % (level 95 %). So a systematic error of the table or of the C++ chains is unlikely, a rare one is not excluded: 1 % would be about 2400 tapes. It says nothing about the tapes
  that are not known, and it confirms the shares only roughly (six rows: 61.5 % covered in the sample, 62.4 % in the table).

## 5. Lower bound (d66f4da), statements only
- `calls_bound`, `call_bound`: `FlatTape Q`, `Valid P`, `Stable P.dropLast`, and a path from `P` to `Q`. No rank and no class. The note names all of this; the two additions in older notes did not (corrected).
- `calls_floor`, `calls_third`, `call_floor`: also `Att (.low f)` (`f < ω^ω`, or a limit), the rank `ε_f` of `P`, `TreeIn Q`. `calls_third` needs `L ≥ 14`; the texts say so.
- **Is there a class tape of the rank?** Yes, wherever a text needs one: `class_flat` (every `f` with `Att`; flat and shortest), `two_calls` and `two_save` (the end is that tape), `one_exact` (first half), `tower_gap_both`, `low_save_both`, `tapes_both` (written out). `Saves` contains one by its definition.
- `m(f) ≤ L` in section 3 of the note needs that the shortest class tape is itself an allowed start: it is stable (`tapeS_good`, `Block.root`), so stable without its last row (`stable_drop`), and no call at all is allowed in `calls_bound`.
- "Not every tape of the class is flat" had no source; an example with six rows is added.
- `two_beat_one` in its docstring leaves out "valid" and "stable without its last row" for the tapes one call away. The module was not changed.
- The work itself was not continued (entry 15 of the blocked list).

## 6. For EXPOSITION.md (not edited)
- Section "Tapes outside the classes" (now one example): four is the least number of rows of a valid tape outside `OrdA`, and all with at most three rows are in the joint class [`least_out`, `three_in`]. No tape whose first four rows are one of the four is in `OrdA` [`four_stay`]; other beginnings outside can have longer tapes inside [`loose_spec`].
- One sentence with numbers, marked as a computation: with five rows 2996 of 4032 valid tapes are in `OrdC`, 417 are not, 619 are not known; with six 198732, 49575, 70221 of 318528. The numbers of valid tapes are Lean [`valid_counts`]. "Outside" says nothing about a rank.
- After "For the joint class no least number of rows is proved": still true. It can be added that a valid tape which is stable without its last row, has rank ε_f, and leads by calls to a flat tape of the recursive class has at least (L+16)/3 rows if L ≥ 14 [`calls_third`], and at ε_(2m−1) one call away exactly 2m+5 [`one_exact`].

## 7. Not checked
- The proofs of the three commits by eye. Their builds and axiom lists were read, not run again; run again: `OpsCountOnce`.
- The runs of 10^9 calls for the eight open tapes with four rows, and the timings.
- Of the covered and outside tapes with six rows all but the sample; the unfinished chains.
- The hand proof in 3 is not in Lean. `scratch/chk.cpp` of `lower-bound` was not run.

## Files
`RoadCrossRootOpsCountOnce.lean`; `scratch/`: `enum.py`, `update.py`, `facts.py`, `Sample.lean` with `sample.py` (`s5.log`, `s6.log`), `Full5.lean` with `full5.sh` (`full5.log`), `One.lean`, `Few.lean`, `Once.log`. `build.log` (3 MB) and `full5.in` are not committed; the official build: 6424 jobs, EXIT 0, at most `propext`, `Classical.choice`, `Quot.sound`.
