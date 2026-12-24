# CROSS-ROOT: a computable table of blocks for the epsilon numbers from ζ₀ up to ζ_ω

24 December 2026 · Claude (Opus 5.6), subagent, with Dot's library `DotCrossRootIterEpsLibrary` · part of row 13 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1325-claude-opus56-eps-zeta`. No safeguard stopped this work.

ζ_x is the x-th fixed point of x ↦ ε_x. "ε-jump in the cone" means: the block followed by `epsStep` is reached by calls from a tape of the chain.

## Missing

- **The epsilon numbers from ζ_ω on and below C are in no table.** `HasNameMulPow` and `NamesC` stay open.
- **A correction to `eps-low/NOTE.md`, last section.** The tapes listed there as "ζ_n, n ≤ 4" do not have these ranks from n = 1 on: the first has rank ζ_(ζ₀), not ζ₁. And ζ_ω is not a number for which no block is known. Both statements were marked as read off and tested, not proved; no Lean theorem is affected. Details in the last section.
- The last section is tests and reading, not proof.
- No bound on the running time. No second reader yet.

## Result [Lean, two modules]

Z is the tape with the four rows `(0 1 2 3 4 5;3) (3 4 5 6;1) (3 4 5 6 7;2) (3 4 5 7 8;2)`.

1. **Z has rank ζ₀, and its ε-jump lies in the cone** (`ztape_rank`; `zblk_jump` for n = 0). Its last row copies the first one; the result of that call is the tape `zetaTape`, which has rank ζ₀.
2. **There is one uniform step.** `zeta_step`: over any block of rank ζ_x, x any ordinal, the three rows `zstep j` = `(3 4 j j+1;1) (3 4 j j+1 j+2;2) (0 1 2 j j+2 j+3;3)`, j the next row number, give a block of rank ζ_(x+1). For the rank the step needs nothing else.
3. **For the cone one tape is enough** (`closing_place`). `closing` is Z, `zstep`, and one more row of form 3 that repeats `zstep`. It is reached from the block of C by a walk of 12 steps, checked in the kernel. All blocks `zblk n` of rank ζ_n are reached from it, and the ε-jump of each lies in the cone (`zblk_jump`).
4. **`zetaOmTab_spec`**, without hypotheses: the table is `Computable`; every entry is a block of epsilon rank whose ε-jump lies in the cone; every epsilon number from ζ₀ on and below ζ_ω is the rank of an entry.
5. **`tabW_spec`**: joined with `tabV`, one computable table has a block for every epsilon number below H that is below ζ_ω or at least C. Names on its class: `names_tabW`; the class contains the old one (`named_tabW`). Product and power are computed on names of ordinals below ζ_ω (`op_below_zetaOm`).
6. **`namesC_of_zetaOm_gap`**: `NamesC` follows from a computable table with allowed entries for the epsilon numbers from ζ_ω on and below C. Before, this began at ζ₀.

How the table works: between ζ_n and ζ_(n+1) the blocks `spine n j` repeat Dot's `feed2`, with rank ε_(w_j), w_0 = ζ_n, w_(j+1) = w_j + ε_(w_j). Every index x in the interval is w_j + y with y < ε_(w_j). An entry takes n, j and a name of y; it compares names and then writes the digits of y over `spine n j`.

Official build: 6642 jobs, no error. Axioms: the usual three. `leanchecker`: exit 0 for both modules.

## ζ_ω and above: a description, no proof

Tests: `tests/*.lean`, with the decisive cone test (`pathK`) and `cmpE`.

**Why the earlier candidates failed.** They put an index after the rows `(3 4 j j+1;1) (3 4 j j+1 j+2;2) (3 4 j j+2 j+3;2)`. The third row there copies the whole block Z into the index, so these rows lead from ζ₀ to ζ_(ζ₀) and not to ζ₁. An index has to stand after the first two rows, that is after `feed2`. The other candidates began with `epsStep`, not with `feed2`.

**What a block of rank ζ_ω looks like.** The tape `closing` above. Its rank should follow from the rule for a closing row (`Block.close`), because its calls give `zblk 2, zblk 4, zblk 8, …`. Its ε-jump lies in the cone [test]. So ζ_ω is no obstacle. In the same way, Z, then `feed2`, then a block X of rank ω·x in the place of the index should have rank ζ_x. Tested with the ε-jump in the cone for X of rank ω, ω², ω³ and three epsilon numbers below ζ₀. For X = Z the ε-jump of this tape is not in the cone, but Z with the three rows of the paragraph before has the same rank, and its ε-jump is.

**Higher up.** The first row, the stub, and m rows `(3 4 5 5+i 6+i;2)`, i = 1, …, m, should have rank φ(m, 0) for m ≥ 2, where φ(1, x) = ε_x and φ(2, x) = ζ_x. For m up to 7 the ε-jump lies in the cone [test]. The same holds for the first three rows with `(3 4 5 6 7 8;3)`, which has a rank above the first six of these; it should be φ(ω, 0). So the tests show no first number at which the way ends. I name none. A test of single tapes cannot show that every epsilon number below C is reached.

**A possible next step:** the index rule: for a block X in place below Z, the tape Z, `feed2`, X has its ε-jump in the cone. That would give ζ_x for x < ζ₀. Repeated, it should lead to φ(3, 0). For all φ(m, 0) together one would want one step from level m to level m+1. The rows suggest one, since `(3 4 5 6;1)` followed by m rows is m times the operation `Product.feed`; I have not tried it.
