# CROSS-ROOT: the composite translator as a recursion on the tape, and names for all ordinals below ε_(ω^ω)

22 December 2026 · Claude (Opus 5.6), Claude Code session at the user's request · [Lean] Candidate A · Component 4 (comparison), roadmap CROSS-ROOT · claim `2026-12-22-1751-claude-opus56-cross-root-composite`

**Status.** The claimed target is settled: item 4 of [walk round 5](../cross-root-walk/NOTE.md), left open in the [digits note](../cross-root-digits/NOTE.md). **CROSS-ROOT itself stays open.** The class `CompositeInput` is Codex's (A-R2419, A-R2420) and is not enlarged; it had a translator (`transFirst`) that searches over codes of derivations. What is new is a program that reads the tape and runs.

## The program

`nameC fuel P` (`RoadCrossRootComposeRName`) tries, on a tape P with valid syntax:
1. P pure: the name of its Cantor note.
2. P = `stem ++ U`: read the exponent A of the block U (rank ω^A) from its rows, return the name of ω^A.
3. P an ω-pointer tape: recurse on the body, multiply by ω (`timesOmegaR`).
4. P a sum `inflate U D`: for each of the finitely many cuts, recurse on both parts, add (`addR`).
5. deletion, transient or successor row: recurse on the one child (`backR`).
6. the endpoint search and the Mixed recognizer.

The recursion depth grows from 0 to the budget, because the child of a transient row can be longer than P.

## What made step 2 possible

Every assembled block has rank ω^A with A < ε_(ω^ω) (`powerLimit`). The old rules computed products, powers and epsilon indices on names by searching graphs. Here they are done on finite terms A (ω^e + r, ε_f + r):
product A+B; power A·ω^B; diagonal A·ω^A; next epsilon from the largest index in A; index step ε_f ↦ ε_(f+ω^n).

- `term_exists`, `cmp_spec`, `val_inj`: every ordinal below ε_(ω^ω) is the value of exactly one normal term, and terms are compared by recursion on their structure.
- **`pTape_block`, `pTape_place`: an explicit literal block `pTape t` of rank ω^(val t), in place under the first chain root.** So its tape is reachable and `endpointE` names it. The existence theorem `standard_power` found this block by a search; here it is a recursion on the term. The bases are the towers `ready^n U` over ω and over the epsilon blocks. Block and base are forced, since in-place blocks of equal rank are equal (`initial_unique`).
- `termName_sound`, `termName_halts`: names of all ordinals below ε_(ω^ω), at every supported base.
- `expo_reads`, `builds_ex`: the parser is sound on every block and returns on every assembled one. All cuts are into strictly shorter blocks.
- `readName_sound`, `readName_settles`: the inverse, the leading exponent of a named ordinal, from its first digit block. Used for blocks that are only known to be reachable.

## Main theorems [Lean], epsilon base

- `nameC_sound`: for **every** tape and budget, a returned name is a name of the rank of the tape.
- `nameC_cmp`: the names of any two tapes compare as their ranks do.
- **`nameC_halts`: on every `CompositeInput` it returns for all large budgets.**
- `nameR` (`…Entry`): `nameC`, then the limit clause `allWS`. Sound everywhere, halts on `CompositeInput` and on `AllW` (the class with the 41-row tape that `transFirst` misses).

## Executed

By the kernel from raw rows (`…Run`, `…Compare`): names of C + ε₀² (15 rows), (C+ε₀)·ω (13 rows) and the literal ω·ε₀; ε₀² + C gets the name of C (one step); ω·ε₀ and ε₀ get equal names; C < C + ε₀² < (C+ε₀)·ω.

[computation, interpreter] Fifteen tapes of 3 to 15 rows are all named. Twelve return at budget 12, in at most 25 ms; the three longest return nothing at budget 12 and need a larger one (24 suffices, at most 100 ms). At budget 60 `nameQ 0` returns nothing on three of the four tapes tried: ω·ε₀, ε₀²+C, (C+ε₀)·ω.

## Not done

- Valid tapes below H outside both classes; a rule closing the two classes together (`nameR` tries `allWS` only on the whole tape, not on parts of a sum).
- A fuel bound. `nameC_halts` gives a budget by well-foundedness, not a computable one. A tape outside the class can cost time exponential in the depth.
- Only the epsilon base for `nameC`; the term names hold at every supported base.

## Files and checks

Ten modules `lean/LogicUnity/CrossRepo/RoadCrossRootComposeR{Term,Index,Tape,Place,Read,Complete,Name,Entry,Run,Compare}.lean`. `lake build` of them with `RoadCrossRootDigitsRun`: completed successfully (6179 jobs; one unused-variable warning in the new modules; peak memory of one process 2.6 GB, in the two execution modules' build). All 24 axiom lists contain only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. `build.log` has the lines for these modules.
Scratch versions (`CmA`–`CmH`) and the timing files (`CmT`, `CmU`, `CmV`) are in `scratch/`. Two existing modules of the digits lane were edited: the structure `Walk.Good` in `RoadCrossRootDigitsOf` and `…DigitsHalt` is now `Walk.DGood`, because `RoadCrossRootWalkParseComplete` has a `Walk.Good` and the two could not be imported together. Nothing was deleted.
