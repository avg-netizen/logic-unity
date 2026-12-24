# audit-combined-14: second reading of the fast programs for Mixed tapes

24 December 2026, Claude (Opus 5.6), subagent. I did not write any of this. Read: `RoadMixedFast{Rows,Word,Parse,Eval,Expr,Tape}` in full (commits 4c3b6f6, 7acbc58), `mixed-fast/NOTE.md`, the places on `lanes/main/mixed/EXPOSITION.md`, and the library definitions that the programs call (`cmpExprFuel`, `collapse`, `cnfMulPow`, `pack`, `spell`, `raiseBlock`, `baseStep`, `copies`; `ONote.add`, `mul`, `cmp` of mathlib).

**Result.** No work of a larger order is left uncharged, for sources that come from the parser. One charge is too small where it stands, but is covered by another one (point 2). The theorems say what the note says. **One sentence on the page is stronger than its theorem** (point 1).

## 1. Errors and corrections

1. **The page `lanes/main/mixed/EXPOSITION.md`, "Recognition", omits a hypothesis.** `decodeFast_eq` and `decodeFast_cost` assume `Base` for the base steps: the step is a segment, and none of its rows begins with 0,1,2,3. Section 3 of the page says that everything holds "for every base" unless a hypothesis is named, and "every base" there means `Jumps T F`. That `Jumps` implies `Base` is not proved; `Base` is proved for the base ε (`eps_base`), for others it is a finite check of the rows (`base_of`). The note `mixed-fast` says this correctly (its section 2, point 6). The places on comparison and canonical tapes speak about the base ε only and are right.
2. **Look-ups of children are charged too low in `exprF`.** The parser's `pack` gives the children as positions in a list (`branch s i = s[i].child`), so child number i costs i steps, all d children about d²/2. `exprF` charges d. This is covered by the charge for the script in the same clause, `FS.read d w`:
   - for a source of the parser the word has d letters, one for each event (`pack`, `spell`);
   - `FS.process` pays at least one step for each node of the script that is not a `seq`, and each letter adds at least one such node, since stored exponents are never 0; so the script pays at least d(d−1)/2 [hand];
   - computed for all words with up to 8 letters (46 234 lists of events): the least charge is 51 for d = 8, the look-ups 28; for one long family, d = 120: 77 585 against 7140 (`scratch/Look.log`).
   For a source that does not come from the parser this argument is not available; `exprF_cost` speaks only about sources of the parser.
3. **"At most 12" is not a safe constant.** For `raiseBlock` I count between 9 and 18 passes over the old step, depending on whether the compiler joins equal subterms; in `tryM` about 35 passes against the charge 8·w. Only the word "constant" matters. Better: "up to a small fixed factor".

## 2. Charge by charge

w = |P| + |B| + 20 is the weight of the call of `look`. "Passes" counts passes over rows.

| Place | Charge | Work I found | Verdict |
|---|---|---|---|
| `look` | w | compare with the seed, two lengths, hash the key twice, compare keys, insert, `raiseBlock` | covered |
| `goM`, per row | 1 | compare one row with the first row of a step | covered |
| `tryM` | 8w | cut off P, build S, F and the step L for the word, compare F, `cut`, rename Q. F can be longer than the input (at most 2w); L has at most \|U\| + \|B\| + 4 rows, since P, Q are disjoint pieces of U | covered |
| `tryM`, end | – | `spell`: for each link the length of the event list again, so up to n² for n events | covered by the n charges 4w in `wordM`, n ≤ w |
| `wordM`, per event | 4w | sum and copy of the list `xs`, `linkGo`, move and compare L, `cut`, rename, drop. `xs` has at most as many members as rows were read | covered |
| `decodeFast` | + 3 | the stem | covered |
| `FS.cnf` | 1 or `nop` | `ONote.add` on the left argument, with one comparison for each term; `mul` by ω^e is one test and one sum | covered (`addN_le`, `mulN_le`; the counts agree with mathlib's clauses) |
| `FS.process` | 1; 3·size + … | two `select`, one `live`, `cnf` of the selected part, one product | covered |
| `chE` | calls × cost | at most 2\|u\|\|v\| calls (`nE_le`); in each at most two calls of `ONote.cmp` (`cmpNONote` asks a < b, then b < a); the fuel is computed once | covered; the factor by hand, as the note says |
| `ontoF`, `addF`, `chP` | `chH` + 1; `nop` + 2 | one `cmpOptExp` for each term passed; one test, one sum | covered |
| `exprF` | 1 + d + … | array of the children, each evaluated once | see 1.2 |
| `tidyF` | 1 + 2 `chE` | the two comparisons of `collapse`; the second one is not always made | covered |
| `pwF` | (k+1)(\|c\|+1) + … | `copies` builds k copies by appending on the right, k²/2 pieces | covered |
| `digF` | 2\|w\| + 2\|r\| + 1 | rename and append | covered |
| `raiseN`, `writeF`, `printF`, `kidsF` | rows written, plus \|xs\| | relabel, lift, append, sums of `xs` | covered |
| `rewriteFast`, `compareFast` | + 3; + `chE` | the stem; one comparison | covered |

**Charged nowhere.** (a) Computing the charges themselves (`esz`, `wt`, `nsz`, `sz`): never more than the charge. (b) Growth of the hash map: when it doubles, all keys are hashed again. This is at most a factor log of the number of entries on the hashing part of the counter, and it stays below the proved bound, since each entry pays for more than one pass over its key. The model says "not counted: memory management"; one should name this case. (c) What the note names: collisions, arithmetic on indices.

## 3. Definitions and statements

- `Base`, `Clean`, `anch`: as described. `rows_clean` speaks about all rows but the first of a source.
- `fits s b r`: r is unchanged by b followed by s; with b a left inverse of s this says that r is in the image of s. `cut`: right, also at the ends: 0 if already the first row does not fit; the first row may be anchored.
- `read_cut`: the reader with all lengths equals the reader with the one length `cut`. The hypothesis `dead` (shorter lengths lead nowhere) is discharged in both uses, `word_eq` and `move_eq`.
- `Runs.cost`: counter after + C·(old size) ≤ counter before + c + C·(new size), so at most c steps and C for each new entry. `new` excludes that the computation of an entry has already saved its own key. `Good` holds for the empty table, from which `parse` starts. `tab_size`: at most ℓ(ℓ+1)² keys, right.
- `decodeFast_eq/_cost`, `exprF_eq/_cost`, `rewriteFast_eq/_cost`, `compareFast_eq/_cost`, `canonQi_*`, `cmpQi_*`: printed and compared with the table of the note, section 3; they agree, with the hypotheses stated there (`Base` for B, and for D in the comparison; `Seg D` in `rewriteFast`).
- `ab` forgets the exponents and keeps their values; `ab_process` is the step that makes the fast script right.

The note's own warnings (counter and program are not a machine; a row is one step; look-ups in a hash map) are correct and enough. I did not look at the times of section 5 or at `MixedTape.lean`.

## 4. Suggested text (for the author of the page)

**lanes/main/mixed/EXPOSITION.md**, "Recognition". Old:

> There is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps, one for each pass over a row: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`].

New:

> If no row of the base steps begins with 0,1,2,3, as for the base ε, there is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`]. A step stands for a pass over a row, up to a fixed factor; that the count covers the work was checked by reading the program, not in Lean.
