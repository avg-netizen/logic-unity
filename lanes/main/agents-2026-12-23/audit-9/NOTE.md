# CROSS-ROOT: ninth audit; `RoadCrossRootMain` and the exposition brought up to date

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-9`. **CROSS-ROOT itself stays open.**
Read against the Lean statements: LOG paragraph, note, claim file and module comments of dd55807 (new-saving) and 890c569 (fast-compare). Statements were read, not proofs.

**Result.** No empty main statement in either lane. Three wrong sentences and two unclear ones in the texts, none about a main result; three wrong comments in modules. All corrected in the texts; the comments are listed.

## (a) Weak or empty statements
- **new-saving**: `Saves f d` contains the shorter tape, a tape of the class with the least number of rows, and the lower bound. So `low_save`, `digits_save`, `terms_save`, `finite_save`, `prefix_save`, `pair_save`, `chain_save`, `last_save`, `last_chain`, `tower_joint`, `tower_gap` say what they should. `tape8_joint`, `tape10_joint` give only the lower bound for the class; the tapes of the class with 9 and 11 rows are in `omega_joint` and `tower_joint`.
- **fast-compare**: every hypothesis has instances: `ofN` gives a name for each notation, `tapeP o` a tape of a chain cone of rank ω^o. `run_log` has a threshold `K`, existence only, and says so; the lower bound there needs none.

## (b) Wrong or unclear
- **W1** (note of new-saving; two comments in `UniqMove`): the rows `(0,1,2,3,4,5)/3 (3,4,5,6)` "begin every tape of the class". False: `S(0,1,2,3,4,5)/3(0,1,2,3,5,6)/3(3,5,6,7)(3,5,6,7,8)`, 7 rows, rank ε₀, is in the class (`tape.sh`). `pair_joint` has the two rows as a hypothesis, and `tape_first` proves them for `tapeS (.low f)`. No theorem is affected.
- **W2** (note of fast-compare): `F_(log u) ≤ H_u` needs `u ≠ 0`; at 0 it says n+1 ≤ n. The theorem has the hypothesis.
- **W3** (same note): `tapeP_ok` is called `tapeW_ok`.
- **W4** (comment of `shift_values`): ω^(ω^3) stands for ω^(ω^(ω^3)); and "not a function of the last exponent alone" contradicts the definition, `shift (… + ω^a) = lateN a`.
- **U1** (LOG, note of new-saving): "the savings do not add up in one tape" is more than `rows_stay` gives. At most one row is new; whether one row can do both in several calls is open, as the note itself says two sentences later.
- **U2** (LOG): "the class needs i+9 rows" holds for `i ≥ 2`; for ω^ω it is 9.

## (c) fast-compare, looked at hardest
- **Index.** mathlib counts from 0 and `ω[i]' = i+1`, `(ω^(b+1))[i]' = ω^b·(i+1)`. Hence x[n] = member 2^(n+1) − 1 + shift. Right in LOG, note, claim and `fs_mathlib`, `fs_note`, `fs_ofN`.
  Checked with the tape tool at five tapes in the chain cone [computation]: ω^(ω^(ω^3)): ω^(ω^(ω^2·2)), ω^(ω^(ω^2·4)); ω^(ω^ω): ω^(ω^3), ω^(ω^5), ω^(ω^9); ω^(ω^(ω^2)): ω^(ω^(ω·3)), ω^(ω^(ω·5)); ω^(ω^(ω^ω)): ω^(ω^(ω^3)), ω^(ω^(ω^5)); ω^(ω^ω+ω): ω^(ω^ω+2), ω^(ω^ω+4). `TestLaw.lean` repeated: 442 triples, all right, shift 1 in 39.
  The law is about the chain cones. The tape `S(0,1,2,3,4,5)/3(0,1,2,4,5,6)/3(0,1,2,5,6,7)/3`, which the tool writes for ω^(ω^ω), is outside them, and its calls have the ranks ω^(ω^2), ω^(ω^4), …. The exposition says so.
- **`fastGrowing`.** `Nat.succ` at 0, `(F'_a)^[i] i` at a+1, `F'_(o[i]) i` at limits; `fast` iterates n+1 times. So F'_i(n+1) = F_i(n)+1 for finite i. At u = 0 the bound `2^(F_u n+1) ≤ F'_(1+u)(2^(n+1))` is an equality: the constant cannot be improved there.
- **Constants.** `chainS m = m² + 3m`. `run_chain_name`: run + 4 ≤ F_x(m²+3m+4). With `fast_between` this gives `run_mathlib`: F'_x(2^(m²+3m+5)). `run_power`: 2^(run+4) ≤ F_a(2^(m²+3m+4)); again with `fast_between`, `run_power_mathlib`: F'_a(2^(2^(m²+3m+4)+1)). `run_log`: index e+1, same argument. All as in the texts.
  Lower bounds at the ω-pointer of a leaf, counters 0 to 3: runs end at 3, 6, 11, 20, and F'_1(k+1) − 1 = 1, 3, 5, 7.
- All other claims of the two lanes match. mathlib's `SetTheory` folder does not contain the word "Bachmann".
- **Axioms** (`Axioms9.lean`): the ten modules of the two lanes, `MainClass` and `MainMore`: propext, Classical.choice, Quot.sound at most. No `sorry`, no `native_decide`.

## (d) `RoadCrossRootMain`
70 theorems in four files (52 in three before). `MainClass`: `shorter_both` added; the comment of `shorter_outside` no longer says "no bound". New `RoadCrossRootMainMore`, 17 theorems:
| Subject | Theorems | From |
|---|---|---|
| `OrdP` | `ordP_rank_set`, `ordP_least`, `ordP_arithmetic` | `ordP_ranks`, `rankP_is_least`, `sumP_spec`, `mulP_spec`, `powrP_spec` |
| `OrdW` | `ordW_rank_set`, `ordW_least`, `ordW_arithmetic` | `ordW_ranks`, `rankW_least`, `addW_spec`, `timW_spec`, `powW_spec` |
| `OrdK` | `ordK_rank_set` | `ordK_ranks` |
| names | `canonical_name`, `names_are_ordinals` | `canon_all`, `ord_lt`, `ord_onto`, `ord_inj` (the parts of `ordIso`) |
| sequences | `sequence_sup`, `sequence_of_tape`, `sequence_bachmann` | `fs_strict`, `fs_lub`, `fs_any`, `bachmann` |
| mathlib | `sequence_mathlib`, `fast_mathlib` | `fs_note`, `fast_between` |
| runs | `run_is_hardy`, `run_between_names` | `run_hardy`, `run_chain_name` |
| rank of the text | `rank_of_text` | `Plain.valid_iff`, `Plain.plainRank_iff` |

Built with `build.sh`: `Main` and the seven modules that import it (`PlainBlocks`, `Trees`, `Leaves`, `Read`, `Written`, `Classes`, `Answers`), 6474 jobs, EXIT 0. The tape tool does not import `Main`.

## (e) Exposition
- Section 5: definition of the fast-growing functions; new paragraph "Comparison with mathlib". New appendix F: more operations (moved from section 5), names and notations, the shift with a table, the bounds between the functions, a table of bounds for runs. The functions are called g_x there, because F_n is used in section 2.
- B.8: `shorter_both`; the joint class with the two kinds of rows, `low_save`, the tape with 8 rows, the towers.
- The main text has 4765 words (4710 before; counted without examples and Lean names, `scratch/wc.py`). Moved to the appendices: the times of `rdF`, the bound for other roots.

## (f) Comments in Lean modules to change
`scratch/comments9.py`: 40 changes in 24 modules, `check` 0 bad. That is the list of audit-8 without the entry for `MainClass`, which is done, and with these three. Not applied.
| From | File `RoadCrossRoot…` | Line | Old | New |
|---|---|---|---|---|
| audit-9 | `UniqMove` | 8 | * **`pair_joint`**: the rows 4 and 5 of every tape of the class, moved to `u`, write in two calls | * **`pair_joint`**: the rows `firstTwo` after the stem, with which the tapes `tapeS (.low f)` begin (`tape_first`), but not every tape of the class, moved to `u`, write in two calls |
| audit-9 | `UniqMove` | 177 | After the stem every tape of the class has a limit row and a copying row `(3,4,5,6)/1`. Moved | Let `C` begin with the stem, a limit row and the copying row `(3,4,5,6)/1`, as shortest tapes of the class at `ε_f` do (not every tape of the class). Moved |
| audit-9 | `OpsNoteLaw` | 172 | /-- The shift is 0 at `ω, ω^ω, ω^(ω^3)` and 1 at `ω^(ω^ω), ω^(ω^(ω^2))`: it is not a function of the last exponent alone. -/ | /-- The shift is 0 at `ω`, `ω^ω`, `ω^(ω^(ω^3))`, `ω^(ω^ω + ω)` and 1 at `ω^(ω^ω)`, `ω^(ω^(ω^2))`, `ω^(ω^(ω^ω))`. -/ |

## Not covered
- Proofs. The search of `short-in-ordz` at ε_ω and ε_(ω^2), cited by new-saving, and the runs `t.txt` were not repeated.
- The lanes tool-4, census, lower-bound and coefficients. `cross-root/README.md` is changed in the working copy (four files, rows for both lanes) and not committed: it holds a row of the census agent whose modules are not committed yet.
- The class test and rank of the tape in W1 come from the tape tool, not from a Lean theorem about this tape.

## Changes in the texts
Applied by `scratch/fix9.py`; after it a few sentences of sections 4 and 5 and of appendices D and F of the exposition were shortened or moved by hand.
- **W1** agents-2026-12-23/new-saving/NOTE.md
  - old: which begin every tape of the class.
  - new: which begin a shortest tape of the class at every attained `ε_f` (`tape_first`), but not every tape of the class: `S(0,1,2,3,4,5)/3(0,1,2,3,5,6)/3(3,5,6,7)(3,5,6,7,8)` of rank ε₀ is in the class [ninth audit, tape tool]. The theorem asks for them.
- **U1** agents-2026-12-23/new-saving/NOTE.md
  - old: - The savings do not add up in one tape. `rows_stay`
  - new: - At most one row is new, so the two kinds of row do not both occur in one tape that leads by unary calls to a tape of the class; whether one row can do both in several calls is open. `rows_stay`
- **U1** cross-root/LOG.md
  - old: The two savings do not add up in one tape that leads by unary calls to a tape of the class: only its last row can be new (`rows_stay`; conclusion by hand).
  - new: A tape that leads by unary calls to a tape of the class has at most one new row, the last (`rows_stay`; conclusion by hand), so the two kinds of row do not both occur in it; whether one row can do both in several calls is open.
- **U2** cross-root/LOG.md
  - old: at a tower of `i+1` letters `ω` the class needs `i+9` rows and
  - new: at a tower of `i+1` letters `ω`, `i ≥ 2`, the class needs `i+9` rows and
- **W2** agents-2026-12-23/fast-compare/NOTE.md
  - old: `fast_log_le` (`F_(log u) ≤ H_u`)
  - new: `fast_log_le` (`F_(log u) ≤ H_u` for `u ≠ 0`; at 0 it fails)
- **W3** agents-2026-12-23/fast-compare/NOTE.md
  - old: (`tapeP_ok`)
  - new: (`tapeW_ok`)
