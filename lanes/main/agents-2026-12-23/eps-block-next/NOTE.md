# CROSS-ROOT: a block for the first epsilon number above C, and a check of `GeminiCrossRootEpsBlocks`

24 December 2026 · Claude (Opus 5.6), subagent · row 13 of `BLOCKED-OPUS56.md`, scoped trial · claim `2026-12-24-*-claude-opus56-eps-block-next`. No safeguard stopped this work.

## Missing

- A checked program that lists a block for *every* epsilon number from C to the height H. `blocksAbove` proves existence only.
- Any table entry for the epsilon numbers from ε_(ε₀) up to C. For these, a block exists (`eps_block_in_cone`), but it is not known that its ε-jump lies in the cone of the chain, which `AtomsOk` asks for. `NamesC` needs this part too.
- The abandoned draft was run once, unchanged. It was not repaired, and its statements were not reviewed one by one.

## The first epsilon number above C [Lean, `RoadCrossRootEpsNext`]

- It is ε_(C+1), because C = ε_C (`next_least`).
- It is the rank of a block with seven rows, ten with the stem (`nextU_block`): the block of C and one ε-jump. The library had this before: `BOPath.Above.Product.next_block`. So existence was never open for this number.
- Neither known family in `MainOpen` gives it: `blocks_desc` does not (`next_not_desc`: sums in descriptions are limits), and `blocks_chain` does not (`next_not_chain`: those ranks are fixed points of ε).
- The standard table `tabS` already writes exactly this block, at place 284 (`tabS_next`), and its ε-jump lies in the cone (`nextU_cone`).

**Correction to what I said earlier.** This number is not a missing first entry. In `scratch/Upto.lean`, `table_upto` shows that `tabS` has a block for ε_a for every a with C ≤ a < C·2. It follows from `stdTab_band` and `cl_run`, both older. So nothing is missing directly above C.

**The next entries.** Up to ε_(C·2), index runs of the plain ε-jump over the block of C are enough. Beyond that, away from the bands above the self-position bases, one also has to run the larger steps (derivative, coefficient, position, self-position) over blocks already built, and to prove that the search finds every number.

## Check of `GeminiCrossRootEpsBlocks`

Verdict: **it holds as stated**, and the existence question of row 13 is answered.

- `blocksAbove` has the type `RoadCrossRoot.Open.BlocksAbove`, our definition, with no hypothesis (`scratch/GCheck.lean`; also written out there).
- The statement is not empty: C and ε_(C+1) are in the range (the latter lies below ε_(C·2), and `tabS` names it).
- Usual three axioms; leanchecker on the module exits 0. No `sorry`, no `native_decide`.
- Method, read in full: go down from the tape of a chain root by calls, in place. At a row for ·ω, the number cannot lie strictly between c and c·ω; at a limit row, choose a call whose rank is still at least the number. The descent ends because the root has a rank.
- It proves more than row 13 asked: a block in the cone for every e with 1 < e < H and c·ω < e for all c < e, at every supported base (`block_in_cone_of_mul_omega_closed`).
- The second part (`eps_advance_in_cone_eps`) has the ε-jump in the cone too, for the epsilon numbers from C to H. For other bases it needs `CoversBase T F`, proved for `epsStep` and `upgrade epsStep` and kept by the larger steps.
- `atomsOk_above_core` is existence only: its table is made by choice. The memo says so itself. I found no over-claim.

## Why the computable version was abandoned

The author gave no reason. The claim says "ABANDONED (stale; closed by the Claude inbox filing after the user confirmed no Gemini web agent is active)". It was left unfinished, not refuted. The filing README says "not built, contains `sorry` (line 106)". What the author's memo says about the obstacle: "Making the table computable would require enumerating the syntactic grammar of blocks produced by `coversBase_lifted` (or deciding epsilon-rank among cone-reached blocks with cone-reached advances)."

The draft (`processed/not-filed-2026-12-24/GeminiCrossRootEpsBlocksComp.lean`, 1543 lines, written to the end) takes the first way: lists of steps from the block of C, each checked by program. One run gave the errors in `scratch/draft-errors.txt`:

| Part of the draft | State in this run |
| --- | --- |
| Every entry of the table above C is a correct block with its ε-jump in the cone (`aboveCoreTab_ok`) | passes, usual axioms |
| The same for its table below ζ₀ (`zetaTab_ok`) | passes, usual axioms |
| Every epsilon number from C to H is in the table (`aboveCoreTab_complete`) | does not check: a syntax error in the decoder lemma (line 640), a missing name `rowAt_last` (lines 937, 1175), type mismatches (lines 1290, 1409) |
| Every epsilon number below ζ₀ is in the table (`zetaTab_all`) | does not check: the `sorry` (line 106) and one rewrite (line 241) |
| The epsilon numbers from ζ₀ to C | stated by the draft as not covered |
| A proof of `Computable` for the table | absent; "computable" is meant as "written without choice" |

The messages look technical, but errors can hide others, and I did not try to repair them.

## What a program that writes the block from a name needs

1. The list of steps instead of the choice of a call. In that form ε_(C+1) is one step: the plain ε-jump, index 1, over the block of C (`scratch/Ev.lean`: the run gives exactly `nextU`). So the number is computable in this way, and the same grammar is the way to the table above C.
2. The proof that every number is reached (`aboveCoreTab_complete`). Then the block for a name is found by searching the table and comparing names.
3. For `NamesC` through `namesC_of_full_table`: also the epsilon numbers from ε_(ε₀) to C, with the ε-jump in the cone, and a proof of `Computable`. `namesC_of_mul_pow` asks for total product and power on names; our programs for these are total exactly when the table is full (`cl_all_iff`), so the same gap stands there.

The table above C alone therefore does not give `NamesC`.

## Files and checks

`lean/LogicUnity/CrossRepo/RoadCrossRootEpsNext.lean`: official build completed (6307 jobs), leanchecker exit 0, usual three axioms (`scratch/build-summary.log`). Scratch: `GCheck.lean`, `Ev.lean`, `Upto.lean`.
