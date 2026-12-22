# CROSS-ROOT: the digits of a named ordinal by one descent, and arithmetic on walk names

22 December 2026 · Claude (Opus 5.6), Claude Code session at the user's request · [Lean] Candidate A · Component 4 (comparison), roadmap CROSS-ROOT · claim `2026-12-22-1713-claude-opus56-cross-root-digits`

**Status.** Target settled: the residual `digitsOf` / `timesOmegaR` / `addR` of [walk round 5](../cross-root-walk/NOTE.md) is defined, proved sound and halting, and executed. **CROSS-ROOT itself stays open**: nothing here covers a new class of tapes.

Notation: `family T n` is the n-th chain root, `ceilingRows T n` its block, `denotesE T (n,ss) x` says that the walk with cuts `ss` from that root ends at a tape of rank x.

## The program

Codex's `findTerms` finds the digits by a scan over codes of evidence lists. Round 5 specified a replacement that needed test tapes, a navigator run for each, and three facts it had not checked. None is needed. One tape descends from the root and always has the form

  `base ++ stack (sumRows pre) (leaf ++ U)`: digits found so far, then a working block U.

A call of `stem ++ U` is a call of this tape with the same child index (`lift_call`), so the walk of the whole tape is its own name and every test is one comparison. One step (`dstep`):

1. U empty: stop, x is the value of `pre`.
2. Some proper prefix of U still gives a tape above x: cut to the shortest one.
3. Transient last row: call it.
4. Initial node over D: the multiplicity is the largest k with `pre + D·k ≤ x`; record (D,k), keep one more copy of D as the working block.
5. Later node: the least child above x.

Rule 2 matters in practice. Without it the descents to 1 and to C were unfinished after 400 steps; with it they take 2 and 7 [computation].

## Proved [Lean]

`RoadCrossRootDigitsOf` (program, invariant `Good`), `RoadCrossRootDigitsHalt`:
- `dstep_spec`: every step keeps the invariant on a strictly lower tape, or ends with the digits.
- `digitsAt_sound`, `digitsAt_halts`: for **any** oracle deciding `x < rank` at the ends of walks from root n, and x below that root, every result is a digit list `Fits (ceilingRows T n) ds x` with positive multiplicities and a walk to its literal tape; all large budgets return the same result.
- `digitsOf_sound`, `digitsOf_halts`: the same with the comparison `ltE` as the oracle of a given name.

`RoadCrossRootDigitsSum`, at every supported base (`Settles p r`: all large budgets return r):
- `timesOmegaR_sound`, `timesOmegaR_settles`: x·ω from a name of x.
- `addR_sound`, `addR_settles`: x+y from names of x and y, across roots.
- `backR_sound`, `backR_settles`: a name of the child of a deletion, transient or successor call gives one of the parent.
- `nameOfCut_sound`, `nameOfCut_settles`: **every x below the height whose cut in the names is decided gets a name, computed from the cut alone.** So for a valid tape P of rank below H it suffices to decide `rank P < c` for named c. This restates CROSS-ROOT; it does not solve it. No such decision procedure is known for all these tapes.

`RoadCrossRootDigitsRun`, by `decide +kernel` at the epsilon base, C = `coreBound`: `c_digits`; names of C·ω (5 steps), C+1 (7), C+C (6); `one_c` with `absorbed` (1+C and C compare equal); `three_digits` (C·ω+(C+1) computed by nested runs and read back as three digits).

[computation, interpreter] With V the rank of the Mixed tape `first`: V·ω, V+C and C+V each in about 2.2 s, names of 26, 28 and 12 steps.

## Not done

- The composite translator that recurses on the last row (round 5, item 4). Its unary and ω-pointer cases and sums now have their arithmetic; the leaves `Assembled` and pure tapes of `CompositeInput` have no walk version yet.
- No fuel bound. The multiplicity search is linear in the multiplicity.
- No theorem that equal ordinals give equal digit walks at one root.

## Checks

`lake build LogicUnity.CrossRepo.RoadCrossRootDigitsRun`: completed successfully (6096 jobs; the four new modules compiled, no error or warning in them; peak memory of one process 1.28 GB). `build.log` has the part for these modules, `build-full.log` everything. All 24 axiom lists contain only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

Scratch files are in `scratch/`; the first program, without rule 2, was replaced in place and is not kept. No existing module was edited, nothing deleted, no commit.
