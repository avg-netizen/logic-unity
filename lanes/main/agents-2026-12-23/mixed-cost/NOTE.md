# mixed-cost: how large and how slow are recognition, comparison and rewriting of Mixed tapes?

24 December 2026, Claude (Opus 5.6), subagent. New modules: `RoadMixedCostChain`, `RoadMixedCostSize`, `RoadMixedCostCompare`, `RoadMixedCostScript`, `RoadMixedCostShare`, `RoadMixedCostParse`. Nobody else has read them or this note.

**Short answer.** The canonical tape is never longer than the tape, and it is a shortest Mixed tape of its rank [Lean]. Comparing needs at most quadratically many calls, without any table [Lean]. The parser and the evaluation of words are polynomial if a table is used [the main steps Lean, the count by hand]. Without a table the evaluation of words is exponential on an explicit family [Lean], and the parser looks exponential [computation].

## 1. Errors

1. In my first tables the step of stage k was counted with 5k+6 rows in place of 6k+6. The program is corrected (now compared with the printed tapes), the tables were run again. No conclusion changed.
2. My first plan for the proof (value of a word from left to right, a link multiplies the last part by ω) was wrong: the word 0, 1, 2 over one leaf has the value E·ω^ω, not E·ω². The proof below does not use it.

## 2. Weak or missing

1. **There is no theorem "polynomial time" in Lean.** Lean has the sizes, the count of calls for comparison and tidying, the bound for the different parts of a script, and the fact that the parser is only called on segments. The counts for the parser and the printer that are put together from this are by hand (section 5), and no machine model is formalized.
2. **The bounds need programs that differ from the library's.** The parser needs a table, and the evaluation of words needs shared parts (or a table). The functions of the library, run as written, have neither. The bound for comparison holds for the library's function as it is.
3. **The function behind `mixed_named` has no bound.** The sentence on the page, "No bound for its running time is proved", stays true for that function. The programs here give a canonical tape as the name of the rank, not the names (n, c) of the page.
4. That the parser without a table is exponential is measured on two families, not proved.
5. The exponent for the parser is crude: at most (ℓ+1)⁸ look-ups by proof, about ℓ^3.7 in the tables.
6. The library's printer (`rows`) mentions the step of the stage before 12 times in the definition of `largeRows` (6 in `movePosition`, twice in `capStep`). Unfolded without sharing this is 12^k at stage k. The parser avoids it with `nextBase`. Read off the definitions, not measured.

## 3. The measure and the machine model

The length of a tape is **ℓ, the number of its rows below the stem** (the stem has three rows). Reasons: the grammar puts blocks of rows together; every count below is natural in rows; and for Mixed tapes the other lengths are polynomially related to it. Over the epsilon step a Mixed tape has at most 6 labels in a row and no label above ℓ+4 [computation, 20000 sources; `scratch/shape.py`]. So the number of labels is at most 6(ℓ+3), the number of symbols with numbers in binary is O(ℓ log ℓ), and in unary O(ℓ²). "Polynomial" means the same for all four.

A table that is not a tape can contain huge numbers. The parser only compares, shifts down and copies them, so its number of steps is bounded in ℓ, and each step is linear in the number of digits.

Counted are calls of the functions, and numbers of rows or nodes that are copied. Sizes of sources: a child is counted at every letter that names it. Sizes of notations below ε₀: `pl f`, the number of letters of the word of f; it bounds the number of terms and every coefficient. This matters: a notation can be exponentially shorter than its word, but the tape contains the word.

## 4. Results in Lean

For every base step T with `Segment T` (all bases of the library), p legal. No theorem needs a large cardinal; `canonical_shortest` has the hypothesis `Jumps T F`, which `epsilon_jump` satisfies.

| Statement | Theorem |
|---|---|
| **The canonical tape has at most as many rows as the tape** | `canonical_tape`; for the program on tapes `rewrite_len`, for the epsilon step without hypothesis `rewrite_len_eps` |
| **No Mixed tape of the same rank over the same step has fewer rows than the canonical one** | `canonical_shortest` |
| The number of rows of a source, as a recursion | `rows_len` |
| The source that the parser returns has at most as many symbols as the tape has rows | `src_size` |
| The expression, and the tidy expression, have at most ℓ symbols, terms of the notations included | `expr_size`, `form_size` |
| **Comparing two sources makes at most 2·ℓ·m calls**, no table | `calls_cmp` (`nE_le`: 2·\|u\|·\|v\|) |
| Tidying makes at most 2ℓ+4ℓ³ calls, comparisons included, no table | `calls_tidy` |
| **The script of the word 0,1,…,m+1,m+1,…,2 has 2^(m+3)−5 nodes** (m ≥ 1, 2m+2 letters), and its tape has 2m+43 rows | `script_size`, `fam_legal`, `fam_rows` |
| The script of a word with n letters has at most 3n²+n+1 different parts, at most 2n+1 nodes outside exponents | `read_subs`, `read_ac` |
| The value of every part has a word of at most n letters | `read_val` |
| **On a segment of a tape the parser calls itself only on segments of the same tape**; there are (ℓ+1)² of them | `move_local`, `descend_local`, `segs_len` |

`cnf` and `scriptToCnf` visit every node, so `script_size` says that the library's `toExpr`, run as written on trees, makes more than 2^(ℓ/2 − 20) calls on these tapes.

### Why the canonical tape is not longer

The elimination of links (`process`) copies parts of the script, so counting symbols fails. Take the letters of a script with the sum e of the exponents around them (`occ`). A *chain* is a list of such letters with falling slots, the leaf last. Its price (`cc`) is built from the top: each letter pays its own weight and those terms of its exponent that the tail does not absorb, where the tail starts at 0 and goes from τ to ω^(e+τ). The script is paid by n (`Pay`) if n splits over its outermost parts and each chain in a loop costs at most the share of the loop.

- A larger tail only lowers the price (`cc_anti`). So a chain that mixes letters of two parts costs at most the sum of its two halves (`cc_split`).
- If a loop (…)·ω^a contains the slot i, elimination makes the loop (x + c)·ω^(b·ω^a), with b and c two copies of the inside. A chain in it is a chain of x and a chain of c under the tail ω^g, where g is the exponent of the best letter i. With this letter on top, the second half is a chain of the old loop. The copied exponents are absorbed by ω^g, so nothing is paid twice (`U.link`).
- So elimination adds prices (`Pay.process`), a word pays for its script (`Pay.read`), and the sorted sum costs at most the price of the script (`Pay.cost`: one term is a chain of one letter).

Then `el_expr` (induction on the source), `el_tidy` (a collapse returns a part), `rl_realize` (a printed expression has exactly its rows).

## 5. The bound for the parser and the whole program [hand]

Program: `text.py` (function `D`), the parser of the library with a table for its calls. A call is D(m, k, P): fuel m, stage k, pattern P.

**Number of different calls.** Each P is a segment of the input with its labels pulled back [Lean, `move_local`; the raise passes P on unchanged]. The fuel starts at ℓ−20 at most and falls with each nested call; the stage grows only when the fuel falls, and a call with |P| < 6k+21 ends at once. So there are at most (ℓ+1)·((ℓ+1)/6+1)·(ℓ+1)² entries.

**Work for one entry.** There are at most (ℓ+1)²/2 pairs (end of the first part, end of the second part). For each pair the word is read by `St`, which tries at most ℓ+1 links and ℓ+1 lengths of a child at each position. *Claim:* for one pair, `St` is called at most once at each position. So an entry needs at most (ℓ+1)⁴ look-ups, and the whole at most **(ℓ+1)⁸ look-ups** for ℓ ≥ 21, each with a comparison of at most ℓ rows.

*Proof of the claim.* `St` goes on only with events that were read correctly, so two histories that end at the same position are two divisions of the same rows. Take the first event where they differ, starting at position W.
- The first row of a child block contains the label 3 (first row of the step); a link row is (0,1,2,…) with the next label at least o ≥ 9. So both events are children or both are links. Two links have length 1, and the target is determined, since the positions are strictly increasing.
- Two children: lengths n < n' of the payloads. The labels of a payload row are 0, 1, 2 or at least o+W. In the first division the row after n payload rows starts a new event. It is not the first row of a child, which contains 3. If it is a link, its target is a position ≤ W, and its label is at least o+W; so the target is W, the label that comes from 3. Hence row n of the payload with n' rows, before shifting, is (0,1,2,3,…), and n ≥ 1.
- In R(k,p) only row 0 has this form: in the seed by inspection; in a move the first part is R(k,·), and in all other rows label 3 became larger or the row is a link or a row of a step. Induction. (20000 sources, stages 0 to 2: no exception, `scratch/shape.log`.)

**The rest, for a tape that is accepted.**
- Expression: each word has n ≤ ℓ letters, the script has at most 3n²+n+1 parts, built with O(n²) operations, since a step does not enter exponents (`read_ac`). With a table each part is evaluated once, by one addition or multiplication of notations with words of at most n letters (`read_val`), or of sums. For sums the same proof with the weights of the leaves (`Hq.process` allows them) bounds each part by the rows that the word needs, so by ℓ; the comparisons of leaves inside an addition are bounded by `nE_le`. There are at most ℓ words.
- Tidy: at most 2ℓ+4ℓ³ calls [Lean].
- Print: the expression has at most ℓ nodes, the result has at most ℓ rows [Lean]. Each node puts its rows together from the rows of its parts, a bounded number of times each, and shifts them; so at most a constant times ℓ² rows are written. The step of stage k is computed in k rounds. The words of powers have together at most ℓ letters.

So **recognition, comparison, canonical source and canonical tape are computable in polynomial time** in ℓ, for one fixed base step, by programs with tables [hand, on the Lean theorems above].

## 6. Tables [computation]

Parser (`tables.py parse`; ℓ rows; look-ups and entries with a table; calls that the same recursion makes without a table, computed from the table):

| family | ℓ | look-ups | entries | without a table |
|---|---|---|---|---|
| second part nested (`right`) 4, 6, 8 | 69, 101, 133 | 1204, 5851, 16341 | 248, 965, 2501 | 3231, 213716, 14110095 |
| child nested (`kid`) 3, 5, 7 | 116, 190, 264 | 1967, 16000, 54793 | 475, 2959, 9187 | 4380, 849299, 178365096 |
| first part nested (`left`) 1 to 4 | 21 to 245 | 8 to 99 | 7 to 31 | 9 to 121 |
| raises, links, many children | up to 189 | at most 56 | at most 15 | at most 65 |

In `right` each further level (16 rows) multiplies the calls without a table by about 8, in `kid` (37 rows) by about 14.5. With a table both grow like ℓ^3.7. The apparent reason: a call on a cut-off payload fails only after it has tried all shorter payloads.

- No position was reached twice in `St` (the claim above), in all families.
- Canonical against given tape, 2 × 40000 random legal sources (`canon.py`, seeds 5 and 6): longer 0, equal 16515 and 16385. All words with up to 7 letters over one leaf, 6 over two, 5 over three, all orders of the leaves: canonical sum longer 0.
- Comparison, 20000 pairs: calls above 2·|u|·|v| 0; the counting program gives the same answers as `text.py`. For u with itself the calls grow linearly in four families.
- Scripts, 4000 random words with up to 12 letters: no exception to the three bounds; at most 4.25 different parts for each letter. For the family of `script_size` the program gives the same numbers for m = 1 to 8.
- An example that becomes shorter, by the library's own functions: 72 rows to 56 (`scratch/AxCost.lean`).

## 7. What a reader has to check

1. That `rl`, `nE`, `nT`, `sz` count what the text says: `rl` is tied to the tapes by `rows_len`; `nE`, `nT`, `sz` are definitions, to be compared clause by clause with `cmpExprFuel`, `tidy`, and the recursion of `cnf`.
2. `segs` and the statement of `move_local`. The hypothesis there is that two readers agree on the segments; the conclusion is that `readMove` gives the same with both. That is the exact form of "is only called on segments".
3. Section 5, above all the claim on `St`, which is not in Lean.
4. `canonical_shortest` compares only Mixed tapes over the same step. It says nothing about other valid tapes of the same rank.

## 8. Checks

- Official builds without errors (`build-summary.log`, `build2-summary.log`). 332 declarations in the six modules, only the three standard axioms (`AxCost.log`). No `sorry`, no `native_decide`. `leanchecker` exit 0 on all six modules (`kernel-summary.log`).
- The statements are not empty: `epsilon_jump` gives `Segment` and `Jumps`; the program accepts the tape of the seed (`decide` in `AxCost.lean`) and the 72-row example.
- Not checked: the parser's own running time in Lean's compiled code; tapes over other steps than the epsilon step in the computations; section 5 by a second reader.

No safeguard stop. Nothing here is about valid tapes outside Mixed, ranks beyond equality, fundamental sequences, or strength.

## 9. Suggested texts

Each old text stands exactly once in the committed file (`scratch/count.log`).

**`lanes/main/mixed/EXPOSITION.md`**

Old: The program reads the table and one of the base steps.

New: The program reads the table and one of the base steps. With a table for its calls it needs a number of steps polynomial in the number ℓ of rows [by hand; that the parser is only called on segments of the tape is proved, `move_local`]. The same recursion without a table seems to be exponential [computation].

**`lanes/main/mixed/EXPOSITION.md`**

Old: about its answers on other tables this theorem says nothing.

New: about its answers on other tables this theorem says nothing. Once two tapes with ℓ and m rows are read as terms and evaluated, comparing them takes at most 2·ℓ·m calls [`calls_cmp`]. The evaluation of the words is exponential if it is run as written [`script_size`], and polynomial if equal parts are shared [by hand from `read_subs`, `read_val`].

**`lanes/main/mixed/EXPOSITION.md`**

Old: "Least" does not refer to the number of rows, and it has nothing to do with least copies.

New: "Least" does not refer to the number of rows here, and it has nothing to do with least copies. But the canonical tape is also a shortest one: no Mixed tape of the same rank over the same base steps has fewer rows [`canonical_shortest`]; so rewriting never makes a tape longer [`rewrite_len`].

**`lanes/main/mixed/EXPOSITION.md`**

Old: No bound for its running time is proved.

New: No bound for the running time of this function is proved. (The canonical tape is another name of the rank among Mixed tapes; it can be computed in polynomial time [by hand, see Recognition and Comparison].)

**`ROADMAP.md`**

Old: From the raw tape: recognition, exact comparison, a canonical representative,

New: From the raw tape: recognition, exact comparison, a canonical representative (a shortest Mixed tape of its rank [Lean, not audited]; polynomial time for all three with tables [hand, N:mixed-cost]),

**`ROADMAP-DETAILS.md`**

Old: a canonical representative of least depth (depth = number of nested base changes, not of rows);

New: a canonical representative of least depth (depth = number of nested base changes, not of rows); **it has also the least number of rows among the Mixed tapes of its rank over the same step, so rewriting never lengthens a tape (`canonical_shortest`, `rewrite_len`); source and expression have at most as many symbols as the tape has rows (`src_size`, `expr_size`); comparison makes at most 2·ℓ·m calls (`calls_cmp`), tidying at most 2ℓ+4ℓ³ (`calls_tidy`)** [Lean, `RoadMixedCost*`, not audited, `lanes/main/agents-2026-12-23/mixed-cost/NOTE.md`]; recognition, comparison and canonical tape are polynomial in the number of rows for programs with tables [hand, on `move_local`, `read_subs`, `read_val`]; as written, the evaluation of words is exponential on an explicit family (`script_size`) [Lean] and the parser seems to be [computation]; no bound for `mixedName`;
