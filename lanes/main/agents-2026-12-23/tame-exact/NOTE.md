# CROSS-ROOT, stage 2c: the exact condition for one root, and a comparison without stability

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-tame-exact`. **CROSS-ROOT itself stays open.**
Modules `RoadCrossRootBasesExact`, `BasesExactNew`, `BasesExactFive`. One common root; ranks are assumed. Used from audit 15: `Sound`, `Fit.snoc` (`RoadCrossRootWqoFit`), `least_five_measure`.
"The scan" is the comparison of A-R2022; `Fit P`: ranked, and the scan is right for all names of `P`.

## 1. Does every root that fails `tameB` and has names defeat the scan? No
- Audit 15 has `fit_not_tame` (rank n, n+6 rows). Here one with rank ω and six rows, **`harmless`** [Lean]: `(0,1,2,3,4)/2 (1,3,4,5)/1 (0,2,4,5,6)/2 (0,1,2,3,6,7)/3` after the two base rows. The longer children come down to the shorter ones by calls that take rows away.
  With at most five rows no root with names is harmless (`least_harmless`).
- **The exact condition** [Lean], `fit_iff` (it takes the question to the unstable limit tapes; it still speaks of the scan and is not a test): a valid ranked root is `Fit` if and only if the scan is right between any two children of each unstable limit tape that is reached.
- For two children `E`, `F`, `F` the longer one, `cross_iff`: if every sequence of calls from `F` passes one tape `V` with as many rows as `E`, the scan is right between `E` and `F` if and only if
  rank E ≤ rank V or rank F ≤ rank V, and the scan is right between `E` and `V`.
  If no unstable limit tape is below `F`, there is such a `V`, and it is `E` itself or the first rows of the completed form of `E` (`gate_two`). `simple_limit` puts this together for one limit tape.
- So the data of a wrong answer are: rank V < rank E and rank V < rank F (`limit_unfit`); this is what `Clash.wrong` uses. [computation] In all cases seen rank E ≥ rank V.
- **`Sound` (audit 15) is not necessary** [Lean], `sound_not_needed`: the six roots `rootG r c` with the row `(0,1,2,6,7)/2` more have a name and are `Fit`, and a call by rule 5 below them changes an earlier row. Hypothesis: they are ranked (true under a normal measure).
- **Not shown**: that the condition can be decided. It speaks of ranks and of infinitely many pairs of children.

## 2. A comparison for unstable roots
- "The smaller call number gives the smaller rank or the same tape further on": the second half is false as it stands. [computation] With seven rows a shorter child can itself be a successor tape that is not below the longer child: `(0,3,4)/1 (2,3,4,5)/1 (1,2,4,5,6)/2 (0,1,2,6,7)/2 (0,1,2,5,7,8)/3`.
  That the ranks of the children do not fall is [conj]; no exception was found, and it is not used.
- What is used instead, **`Law P`**: for any two children of an unstable limit tape one has a tape below it with a certificate `sameB` of the rank of the other: calls by rules 2 and 5 (take the last row away; copy and complete) on either side, and predecessors of two successor tapes together.
- **`ncmp`** [Lean]: the old scan at stable tapes; elsewhere equal calls together, and where the addresses part a search for a certificate, over which the address is carried. **`ncmp_sound`**: every answer is right at every valid ranked root. **`ncmp_total`**: under `Law` it always answers.
- **`Law` holds** [Lean] for roots that pass the test (`law_tame`); for all ranked roots in which no limit tape is below a child of an unstable limit tape (**`law_noLim`**); for `limR`, where the scan is wrong (**`limR_law`**).
- [computation] Roots with six and seven rows whose first three children have a computed infinite rank: a certificate was found for 98 pairs, for 4 the search ended at its bound, none was refuted. For most candidates (1003 and 13215) the ranks were not found within the bound, so this says little.

## 3. Canonical names
- [Lean] `Right.exact`, `Right.iso`: canonical names follow from any comparison that is right, and the accepted names do not depend on it (`Right.same`). **`Law.exact`**, `Law.order`: so they exist for every valid ranked root with `Law`; `limR_exact`: all ordinals below ω at `limR`.
- **It does not go through for all valid ranked roots.** `four_no_answer` [Lean]: at `rootF 4` (five rows), if it is ranked, there are names below the children 0 and 1 for which `ncmp` never answers.
  Reason: over a common beginning of five rows the forced calls from child 0 keep the row `(3,6,7)/1` until the first limit tape; below child 1 only `(0,1,2,6,7)/2` and `(0,1,2,3,6,7)/3` can stand there. In the other direction the same with the two rows exchanged.
  This is a failure to answer, not a wrong answer.
- `five_answers`, `least_no_answer` [Lean]: with at most five rows only `rootF 3` and `rootF 4` can fail; if every valid tape has a rank, five is the least number.
- **`rootF 3` is not decided.** [computation] The rows over the common beginning differ in the same way, but the forced calls did not reach a limit tape in 118 and 234 steps (tapes of more than 900 rows).

## Not covered
A comparison that is right and always answers at `rootF 4`; a test for `Law`; whether `Law` holds at all roots with six rows; ranks of the two five-row roots without a hypothesis; anything about two roots.

Files: `scratch/a1–a4, a3b, b1, c1, d1, e1.lean` (sources), `assemble2.py`, `AxE.lean`; programs `exact.py` (condition against brute force, six and seven rows, no difference), `law.py`, `meet*.py`, `low.py`, `comm.py`, `rf*.py` with their outputs; `build-summary.log`.

Correction, 23 December, audit 16: the rules are now numbered as in the exposition, section 1 (before: "rules 1 and 3" for rules 2 and 5).
