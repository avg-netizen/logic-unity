# Second reading of the tables of blocks (`eps-table`, `eps-low`, `eps-zeta`)

24 December 2026 · Claude (Opus 5.6), subagent, reader · row 13 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1319-claude-opus56-eps-table-read`. No safeguard stopped this work. Read in full: `RoadCrossRootEpsTab`, `…All`, `…Comp`, `…Names`, `RoadCrossRootEpsLow`, `…LowNames`. `RoadCrossRootEpsZeta`, `…ZetaNames`: second part, at the end.

## Errors and what is missing

**No error in Lean.** The theorems say what the notes say. In the texts:

1. **ROADMAP, "The names now reach `NamedC tabW`, with all epsilon numbers below ζ_ω and from C to H".** This suggests that tapes of these ranks had no name before. They had: already `NamedC tabS` contains a tape for *every* epsilon number below H, also between ε_(ε₀) and C (`old_names`). What a larger table adds are products, powers and self-powers over blocks of such ranks.
2. **ROADMAP, "would follow from a table".** The hypothesis is stronger: the table must be computable, and the ε-jump of every entry must lie in the cone.
3. **STATE, "it would need blocks for all epsilon numbers below H".** Out of date: such blocks exist (`eps_block_in_cone`). What is missing is the computable table with the ε-jump in the cone, and only on this way to `NamesC`.
4. **Not only numbers from C to H are in the table.** An entry that fails its test is the block of ε₀, which lies below C (`entry_lo`). The notes do not say so. Nothing depends on it.
5. **`namesC_of_gap` and `namesC_of_zeta_gap` go in one direction.** It is not proved that `NamesC` gives such a table, nor that the hypothesis is true, not even without "computable". "Reduced to" is to be read in this way. The header of `…TabNames` says that the numbers of the gap "cannot be left out"; that holds for this way to `NamesC`, not in general.

## Answers

- **Computable.** `Computable` of mathlib, for the function from ℕ to lists of rows: some partial recursive function computes it and always halts. Proved for the plain ε-jump only. No bound on time.
- **Allowed entries (`AtomsOk epsStep A`).** For every k there are a and n such that `A k` is a block of rank ε_a, and `stem ++ advance (A k)` is reached by calls from the n-th tape of the chain. `advance` is the ε-jump appended (`advance_step`). So the rank is also below H (`entry_hi`).
- **Every epsilon number.** The statement is about all ordinals a with C ≤ ε_a < H, limits and C itself included; C comes from the empty list of steps. Below: all a with ε_a < ζ₀. `zeta` is the least fixed point of a ↦ ε_a (`zeta_least`).
- **How limits are reached** (`…All`). At a row for ·ω the proof takes a finite number of copies that passes the target; at a limit row a call whose rank is still large enough; then induction on the calls of the block used as data. I found no gap and no hidden hypothesis; `CompCoversBase` is a hypothesis for other bases and is proved for the ε-jump.
- **`NamedC tabU`.** The leaves are those of `OrdC`. A product, a power or a self-power is in the class only if the ranks of its parts are in `Cl tabU`: the closure of 0 and the ranks of the table under + and ω^x. The class lies in `OrdC` (`NamedC.toC`). That it is larger than `NamedC tabS` as a class of tapes is not proved; the note says so.
- **`names_tabU`, `names_tabV`.** One partial recursive function. It must halt with a name on every valid tape of the class with a rank below H; nothing is asked elsewhere.
- **The hypothesis of `namesC_of_gap`** is not empty, since ε_(ε₀) < C, and not met by the table at hand (`not_yet`). It is equivalent to a full table (`gap_iff_full`, `zeta_gap_iff_full`). I know no contradiction and no proof.
- **`gap_leaf`** holds for every epsilon number below H, not only in the gap. Existence, from `eps_block_in_cone`.
- **`op_below_zeta`**: for names of x, y < ζ₀ all large budgets give the same name, and it is the name of x·y, x^y or ω^x.

**From whom.** Two Gemini modules are used. From `GeminiCrossRootEpsBlocks`: one equation (`attach_pairAt_eq_upgrade`) for the table, and `eps_block_in_cone` for `gap_leaf`; `blocksAbove` is not used. From `GeminiCrossRootNamesBridge`: `names_namedC_of_computable` and `namesC_of_full_table`. I read the two statements against `Names` and `NamesC` of `RoadCrossRootMainOpen`: they have no further hypothesis. The part below ζ₀ uses Dot's `DotCrossRootIterEpsLibrary`; in the statement only `zeta` comes from there. Older modules by Dot and others lie further down (`scratch/closure.lean`).

## The main theorem in other words [Lean, `scratch/Own.lean`]

`own`, `ownV`: stated only with the plain definitions of the exposition (`Plain.PlainBase.Block`, `Plain.H`, `Reached`, `T`, `epsJump`), and derived from `epsTab_spec` and `tabV_spec`:

> There is a computable list A of lists of rows. Each A k is a block; its rank z has ω^z = z and z < H; A k with the ε-jump behind it is reached by calls from a tape of the chain. Every e < H with ω^e = e that is at least the rank of the eight rows is the rank of an entry (`ownV`: also every such e below the least fixed point of a ↦ ε_a).

New and useful for the notes, in the same file:

- **`gapU`**: for x < C, x is in `Cl tabU` exactly if x < ε_(ε₀). The note of `eps-table` had read this off without a proof.
- **`gapV`**: for x < C, x is in `Cl tabV` exactly if x < ζ₀. So the closure did grow (`grew`), and the gap of `tabV` is exactly from ζ₀ to C.

## The first entries [computation, `scratch/Ev*.lean`]

| Place | Rows | Rank |
| --- | --- | --- |
| 0 | 3 | ε₀, the filler |
| 2 | 5 | C |
| 444 | 8 | ε_(C·2) [Lean, `at444`] |
| 1852, 3252 | 10, 12 | larger, in this order |
| 1 979 653 | 7 | ε_(C+1): the same rows as `nextU` |

- The first 6000 places hold only five different blocks, first at the places 0, 2, 444, 1852, 3252.
- Ten lists of steps were compared in the order in which they should rise, by `cmpE` on names from `endpointE` (older programs, proved right): all rise, and for all ten the ε-jump is in the cone.
- Below ζ₀: the entry at the name of 1 has the rank of the ε-jump over ε₀; the entry at the name of ε₀ is larger and below C. The first 1200 places hold only the filler.
- The block Z of `eps-low` (`rootZero` with the row `(3 4 5 7 8;2)`): same rank as `zetaTape` by `cmpE`, whose rank is ζ₀ by `zeta_rank`; ε-jump in the cone: yes.
- Not done: the names from `nameCl tabS` for the same entries. That run passed 5 GB of memory and I stopped it.

## Texts, old and new

The words on ζ_ω and `tabW` are kept as they stand; I have not checked them yet.

**ROADMAP.md, row CROSS-ROOT**

Old: The names now reach `NamedC tabW`, with all epsilon numbers below ζ_ω and from C to H (`tabW_spec`, `names_tabW`); `NamesC`, names for all of `OrdC`, would follow from a table for the epsilon numbers from ζ_ω on and below C (`namesC_of_zetaOm_gap`) [Lean, partly after a draft by Gemini, no second reader yet; N:eps-table, N:eps-low, N:eps-zeta].

New: The names now reach `NamedC tabW`: products and powers may also use blocks whose rank is any epsilon number below ζ_ω or from C to H (`tabW_spec`, `names_tabW`). `NamesC`, names for all of `OrdC`, would follow from a computable table of blocks, with the ε-jump in the cone, for the epsilon numbers from ζ_ω on and below C (`namesC_of_zetaOm_gap`) [Lean, partly after a draft by Gemini; N:eps-table, N:eps-low, second reader N:eps-table-read; from ζ₀ to ζ_ω N:eps-zeta, no second reader yet].

**EXPOSITION.md, "Epsilon numbers"**

Old: [`epsTab_spec`, after a draft by Gemini; no second reader yet]
New: [`epsTab_spec`, after a draft by Gemini, second reader N:eps-table-read]

Old: [`zetaTab_spec`, `zetaOmTab_spec`; no second reader yet]
New: [below ζ₀ `zetaTab_spec`, second reader N:eps-table-read; from ζ₀ on `zetaOmTab_spec`, no second reader yet]

Old: no such list is known in which the ε-jump of the block can be used as well; with it `NamesC` would hold
New: no such program is known in which the ε-jump of the block can be used as well; with one `NamesC` would hold

**STATE.md**

Old: - it would need blocks for all epsilon numbers below H.
New: - on the way through a table it needs a program that lists blocks, with the ε-jump in the cone, for all epsilon numbers below H; the blocks exist (`eps_block_in_cone`), the program is missing for a part of those below C.

Old: - epsilon numbers from ε_(ε₀) to C in the table, so ω^x on all names;
New: - the remaining epsilon numbers below C in the table (from ζ_ω on, N:eps-zeta), so ω^x on all names;

## Checks

`scratch/Own.lean` checks; the usual three axioms for its theorems, no `sorry`. The kernel replays of the modules are C's (`eps-table`, `eps-low`: exit 0); I did not repeat them.

# Part 2: `RoadCrossRootEpsZeta`, `RoadCrossRootEpsZetaNames`

Only what is proved in the two modules was read: statements, definitions, texts. The last section of `eps-zeta/NOTE.md` (tests, ζ_ω and above) was not checked.

## Errors and what is missing

**No error in Lean, and none in the texts.** Three remarks:

1. ζ_x is counted from 0: ζ_0 is the first fixed point of a ↦ ε_a. "The x-th fixed point" in the LOG and in the note is to be read in this way.
2. `zetaOmTab` too contains the filler, the block of ε₀, which lies below ζ₀.
3. The module gives ζ_ω ≤ C (`zetaOm_core`). If the two were equal, the hypothesis of `namesC_of_zetaOm_gap` would be empty and `NamesC` proved. They are not: ζ_ω < C (`zetaOm_lt`), from φ(ω,0) < C in `GeminiCrossRootFreeBaseVeblen` (Gemini). `NamesC` stays open.

## What the theorems say

- **ζ_x** is `deriv (fun a => ε_ a) x`, the function that counts the fixed points in order (`zeta_enum`). ζ_ω is the supremum of ζ_0, ζ_1, … (`zeta_lub`), as the page says.
- **`zeta_step`**: for every ordinal x, over every non-empty block of rank ζ_x, the three rows `zstep` give a block of rank ζ_(x+1). It says nothing on the ε-jump.
- **`zblk_jump`**: for every natural number n, `zblk n` is a block of rank ζ_n, and its ε-jump is in place below the block of C. So it is reached already from the first tape of the chain (`blocks`).
- **The ranks are right.** They are proved in Lean by induction from `ztape_rank`, not read off. The misreading of C concerned other tapes: their third added row is `(3 4 j j+2 j+3;2)`, that of `zstep` is `(0 1 2 j j+2 j+3;3)`. The rows given in the note are those of the definitions (`ztape_rows`, `zstep_rows`).
- **`zetaOmTab_spec`**: `Computable`, allowed entries, and every a with ζ_0 ≤ ε_a < ζ_ω, limits and all ζ_n included. The test in the table compares names; with a wrong or missing name it gives the filler.
- **`tabW_spec`, `names_tabW`, `named_tabW`, `op_below_zetaOm`**: as for `tabV`, with ζ_ω in place of ζ₀.
- **`namesC_of_zetaOm_gap`**: one direction, a hypothesis, as before.

From whom: the blocks `feed2`, `lib` and the rule for digits are Dot's; from Gemini only `names_namedC_of_computable` and, through `namesC_of_gap`, `namesC_of_full_table`.

## In other words [Lean, `scratch/Own2.lean`]

`blocks`, `step`, `ownW`: the blocks of rank ζ_n, the step with its three rows written out, and the joined table, all with the plain definitions of the exposition only. The usual three axioms, no `sorry`.

One entry was evaluated (`scratch/Ev6.lean`): n = 0, j = 0 and the name of 1 give the four rows of Z with the ε-jump behind them; its rank equals that of the jump by `cmpE`. A wider evaluation was too slow, and I ended it.

## Texts, old and new

**ROADMAP.md, row CROSS-ROOT**

Old: [Lean, partly after a draft by Gemini; N:eps-table, N:eps-low, second reader N:eps-table-read; from ζ₀ to ζ_ω N:eps-zeta, no second reader yet]
New: [Lean, partly after a draft by Gemini; N:eps-table, N:eps-low, N:eps-zeta, second reader N:eps-table-read]

**EXPOSITION.md, "Epsilon numbers"**

Old: [below ζ₀ `zetaTab_spec`, second reader N:eps-table-read; from ζ₀ on `zetaOmTab_spec`, no second reader yet]
New: [`zetaTab_spec`, `zetaOmTab_spec`, second reader N:eps-table-read]

Old: [`namesC_of_zetaOm_gap`; no second reader yet]
New: [`namesC_of_zetaOm_gap`, second reader N:eps-table-read]
