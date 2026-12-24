# CROSS-ROOT: a computable table of blocks for the epsilon numbers from C to H

24 December 2026 · Claude (Opus 5.6), subagent, on a draft by Gemini · row 13 of `BLOCKED-OPUS56.md` · claim `2026-12-24-*-claude-opus56-eps-table`. No safeguard stopped this work.

## Missing

- **The epsilon numbers from ε_(ε₀) on and below C are in no table.** Each is the rank of a block in the cone, but it is not known that the ε-jump of such a block lies in the cone. So `HasNameMulPow` and `NamesC` stay open.
- No bound on the running time. The table searches lists of steps with a budget; "computable" says nothing about speed.
- The table is proved computable for the plain ε-jump only. That it reaches every number is proved for other bases under a hypothesis (`CompCoversBase`).
- No second reader yet.

## Result [Lean, four modules]

`aboveCoreTab epsStep : ℕ → Pat` lists blocks. `epsTab_spec`, without hypotheses:

1. it is `Computable` in the sense of mathlib;
2. every entry is a block whose rank is an epsilon number, and its ε-jump lies in the cone of the chain (`AtomsOk`);
3. every epsilon number from C on and below H is the rank of an entry.

This answers the part of row 13 from C to H, now with a program and not only by existence.

| Module `RoadCrossRootEpsTab…` | Content | From whom |
| --- | --- | --- |
| (no suffix) | steps, tests, decoding, the table; every entry is correct (`aboveCoreTab_ok`) | Gemini's draft; `decodeProg_onto` rewritten |
| `All` | every number is reached (`aboveCoreTab_complete`, `epsTab_all`) | Gemini's draft, repaired |
| `Comp` | the same table on numbers (`tabE_eq`), computable (`epsTab_computable`) | new |
| `Names` | what it gives for names | new; uses two theorems of `GeminiCrossRootNamesBridge` |

**The gaps in the draft were all technical.** No statement was changed. Repaired: the syntax of one binder in the decoder lemma; two hypotheses used up before they were needed (`inscribeIter_ok`); a missing `open` for `rowAt_last`; four reflexivity terms; one implicit argument; the step from the tape to the cone, taken from the checked module `GeminiCrossRootEpsBlocks`; one rewrite before simplification. Left out: the part below ζ₀ with its `sorry`, the case of the base `upgrade epsStep`, and the last part of the draft.

**How it works.** An entry is a list of steps from the block of C. A step repeats a feed, a reader or a self-position segment, or writes an index run, always over a base built from the ε-jump. The blocks used as data must be found in the cone within the budget. The proof that every number is reached follows `eps_advance_in_cone` and keeps the list of steps.

## What this gives for names

- `tabU`: the standard table `tabS` and the new one together. It has a block for every epsilon number below ε_(ε₀) and for every one from C to H (`tabU_spec`).
- `names_tabU`: one partial recursive function names the ranks on `NamedC tabU`. This class contains the earlier `NamedC tabS` (`named_more`). In it, products and powers may also use blocks whose rank is any epsilon number from C to H (`cl_core`). That the class is strictly larger is not proved.
- **`NamesC`:** not proved. `namesC_of_gap` says what is left on this way: a computable table with allowed entries for the epsilon numbers from ε_(ε₀) on and below C.
- The gap cannot be skipped: every epsilon number in it is the rank of a leaf of `OrdC` (`gap_leaf`).
- **`HasNameMulPow`:** not proved. It asks for product and power on all names. Our programs answer exactly when both ordinals are built from ranks of the table by sums and ω^x, so with `tabU` they miss, for example, every epsilon number in the gap. (For `tabS` this is `cl_gap`; for the new table I read it off the steps, which start at C and only go up. It is not proved in Lean.)

## What remains between ε_(ε₀) and C (description only, not started)

- Known: for every epsilon number e in the gap there is a block of rank e in the cone (`eps_block_in_cone`). To prove: one can choose the block so that its ε-jump is in the cone too; then: write the choice as a list of steps, as here.
- The lower part, up to ζ₀ = φ(2,0): Gemini's draft has a table (`zetaTab`). Its entries are proved correct there. That it reaches every number below ζ₀ needs two repairs: the lemma with the `sorry` (a tape reached from another has no larger rank) and one rewrite. They look technical; I did not try them.
- The upper part, from ζ₀ to C: nothing is written, also not in the draft. The proof above C starts from the block of C and builds upwards with bases over the ε-jump. Below C there is no such start: one would have to describe, step by step, the tapes that come from the block of C itself by calls, and show that the ε-jump fits there. This is a mathematical question, not a repair.

## Checks

Official build of the four modules completed (6637 jobs); leanchecker exit 0 on them and on `GeminiCrossRootNamesBridge`; usual three axioms; no `sorry`, no `native_decide` (`scratch/build-summary.log`).
