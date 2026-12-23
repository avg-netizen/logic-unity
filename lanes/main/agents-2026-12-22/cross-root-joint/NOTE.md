# CROSS-ROOT: one recursion that carries any limit clause, and the exact rest

22 December 2026 · Claude (Opus 5.6), Claude Code session at the user's request · [Lean] Candidate A · Components 4, 6, roadmap CROSS-ROOT · claim `2026-12-22-1848-claude-opus56-cross-root-joint`

**Status.** The claimed target is settled. **CROSS-ROOT itself stays open**; it is reduced to the *prime* limit tapes defined below. Follows the [composite translator](../cross-root-composite/NOTE.md), which applied the limit clause only to a whole tape.

## 1. Parts of a ranked tape (`RoadCrossRootJointParts`)

- `sum_parts`: if an isolated sum U + D (U stable) is ranked, both summands are ranked and the ranks add up. `omega_part`: the same for the body of an ω-pointer tape. `unary_part`: the child of a unary call has rank at most that of the tape.
- `parts_induction`: recursion on parts terminates. The measure is the ordinal height of the tree of calls, then the length. Length alone fails (a transient call makes the tape longer); height alone fails (the right summand may be as tall as the sum, `tall_right`).

## 2. The program over a clause (`…JointProgram`, `…JointRest`)

A clause g takes a budget and a tape and returns a name or nothing. `nameJ g` is the recursion of `nameC` with g tried at every tape it meets.

- `nameJ_sound`: sound on every set of tapes that contains the parts of its members and on which g is sound: all tapes (`all_closed`), or the tapes ranked below H (`low_closed`, from part 1). So a clause that is sound only below H can be used.
- `nameJ_halts`: if g settles on K, `nameJ g` returns on `JointInput K`: the composite inputs and K, closed under isolated sums, ω-pointers and unary calls.
- **`law_extends`: every limit law for a class K (`LimitLawOnC K f`) extends to the targets in `JointInput K`.** A future clause needs only its own law.

## 3. The rest (`…JointRest`)

A tape is **prime** when it is a valid limit tape, no composite input, no isolated sum of two proper summands with stable left one, and no ω-pointer over a stable isolated body.

- **`joint_of_primes`: a valid ranked tape is in `JointInput K` as soon as its prime parts are in K.** `prime_part`: a tape outside has a prime part outside K.
- **`translator_of_primes`: a clause that is sound on the tapes ranked below H and settles on the prime ones gives names for all valid tapes below H.**
- `Prime.shape`: a ranked prime tape reaches a deletion, or is an ω-pointer tape whose body starts with the leaf row and is unstable or not isolated, or is a closing row `stem ++ closeAt U S`.

Relation to A-R2421: there the full question was reduced to a rule for all limit tapes, which may consult names of children. Here the rule is needed only on prime tapes, and gets only the tape.

## 4. The instance (`…JointWide`)

`nameA` = `nameJ` over `allWS`. `nameA_sound` and `nameA_cmp` on every tape; `nameA_halts` on `JointInput AllW`.
**`closure_larger`**: the ω-pointer tape `wide` over the 41-row tape `missed epsStep` is a target in the closure, is no composite input and is not in `AllW`. `m0_prime`: the 41-row tape itself is prime.

[computation, interpreter] With M the 41-row tape and C = `stem ++ factorRows`, at depth 2 and budget 40: M·ω, M+1, M+C and C+M (42 to 47 rows) are named in about 2.8 s each and M+M (80 rows) in 5.6 s. The recursion without the clause names none of the five at that depth and budget. These runs call `compJ` at a fixed depth, not `nameJ`, which also tries every smaller and larger depth up to the budget.
Kernel: `decide +kernel` on M·ω was stopped at 5 GB of memory after 34 s, without a result. No kernel-executed instance here.

## Not done

- No new prime tape is named. Known open cases: prime tapes that reach a deletion (Dot's claim `2026-12-22-1838`), closing rows over bases that are not Mixed-recognized, words outside the grammar of `AllW`, non-isolated or unstable ω-pointer bodies.
- The clauses of `Covered13` for the ε-step and for interior pointers return names in the older code form. They are not converted to a `LimitCodeC`, so not plugged in.
- [hand, not started] For closing rows over an arbitrary named base the missing operation is: from a name of z, a name of G(offset G z + δ). The rank law `jump_expr_close` needs only that the base has ε rank; the present clause gets the offset from a Mixed description of the base.
- No fuel bound.

## Checks

`lake build LogicUnity.CrossRepo.RoadCrossRootJointWide`: completed successfully (6183 jobs), no warning in the four modules, peak memory of one process 0.67 GB. All 14 axiom lists contain only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. `build.log` has the lines for these modules. Drafts `JA`–`JD`, the interpreter run `JE` and the stopped kernel run `JF` are in `scratch/`. No existing Lean file was edited; nothing was deleted.
