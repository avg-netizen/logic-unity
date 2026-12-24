# From names for `OrdC` to names for `OrdA`

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1502-claude-opus56-names-c-to-a` · a scoped trial on part of blocked row 1. No safeguard stopped this work.

**Result.** The two questions are one question:

> **`NamesA` ↔ `NamesC`** (`namesA_iff_namesC`) [Lean]

So no extra statement X is needed between them. If someone settles `NamesC`, nothing more is missing for `OrdA`.

## Missing, and weak points

1. **`NamesC` and `NamesA` are both still open.** Nothing here proves or refutes one of them.
2. Nothing follows for `MainQuestion`: there are valid tapes outside `OrdA`. Nothing is shown for the class `OrdB` either.
3. On the way with tables one gap is left, and it is the same for both classes: a computable table of allowed blocks for the epsilon numbers from ζ_ω on and below C (`namesA_of_zetaOm_gap`, from our `namesC_of_zetaOm_gap`). That `NamesC` gives such a table is not proved, so the table may ask for more than `NamesC`. Gemini reports today that the gap begins only at φ(ω,0) (`namesC_of_phiOm_gap` in `_Inbox/gemini/logic-unity/GeminiCrossRootEpsLevel.lean`). I read only that statement; it is not checked by us and not used here.
4. The proof uses Gemini's `namesA_of_mul_pow_and_wideT` and `namesC_of_mul_pow` from `GeminiCrossRootNamesBridge` (provisional) and `block_in_cone_of_mul_omega_closed` (checked, N:eps-block-next). The statement `namesA_iff_namesC` itself contains only definitions of ours (`RoadCrossRootMainOpen`), and Lean checks the whole proof.
5. The program is a search. It is computable, but nothing is said on its running time, and it was not run on a tape.
6. No second reader yet. The two modules are imported by no root file.

## 1. What `OrdA` has beyond `OrdC`

Only one thing: as leaves it also allows the wide blocks (`WideT`). Products, powers and self-powers are the same operations in both classes, but in `OrdA` they may mix wide blocks with the others.

| Part | Rank from the ranks of the parts? | Name from names of the parts? |
|---|---|---|
| product x·y, power x^y, self-power | yes, a function of the ranks | yes, given `NamesC`; and only then (`namesC_iff_mul_pow`) |
| wide block | rank ω^e, where e is the value of a finite term that a program reads from the block (known: `rdF`) | yes, given a program for ω^x on names (`namesWide_of_pow`) |

The terms of wide blocks are built from C, from ε_c, and from the c-th point after p of a section (stage i, coefficient q). All their epsilon numbers are either ε_c with c < ε₀ or at least C (`gd_attT`). So the gap between ζ_ω and C plays no part in the wide blocks themselves.

## 2. The theorems

`RoadCrossRootNamesCtoA`:

| Name | Content |
|---|---|
| `power_block` | every ω^a below H is the rank of a block of `OrdC` |
| `block_program` | given `NamesC`: a program finds such a block from a name of ω^a |
| `mul_pow_of_namesC`, **`namesC_iff_mul_pow`** | `NamesC` holds exactly if x·y and x^y are computable on names |
| `namesA_iff` | `NamesA` ↔ `NamesC` and names for the tapes over one wide block (`NamesWide`) |

`RoadCrossRootNamesCtoAWide`:

| Name | Content |
|---|---|
| `term_program` | a name for the value of a term, from ω^x on names |
| `namesWide_of_pow` | names for the tapes over one wide block, from ω^x on names |
| **`namesA_iff_namesC`** | the result |
| `namesA_of_zetaOm_gap` | the table that would settle `NamesC` settles `NamesA` |

No circle: `NamesWide` is weaker than `NamesA` by its form (it speaks of single wide blocks only), and it is proved from `NamesC`, not from `NamesA`.

How the second step works. For an epsilon number from C on, the program writes a tape below a fixed root and reads its name there. The step is the program `recordR` that the lane already had for described numbers. Two points had to be changed.
- The digits ω^e of an index can now be any powers. The tape of ω^e is searched for by its name; it exists below the root by `carries`.
- The list of tapes written earlier is now good for all stages at once (`Hs`). The older theorem asks that the stages do not go down inside a term (`Printable`).

## 3. The way by comparisons

A comparison on `OrdC` does extend to `OrdA`: put the theorem together with `namesC_iff_comparesOn` and `namesA_iff_comparesOn` (Gemini, checked N:check-gemini-1). I found no shorter way that extends the comparison directly by the operations. The hard case there is a wide block against a tape of the cone, and that is the same as a name for the wide block.

## 4. In plain words

A tape of `OrdA` is put together from blocks by product and power. Some blocks are of the wide kind, which `OrdC` does not have. If a program can name every tape of `OrdC`, then it can also multiply and raise to powers on names, because `OrdC` contains a tape for each such product and power. With powers of ω on names one can follow the description of a wide block step by step and write down a name for it. So everything in `OrdA` gets a name. After an answer for `NamesC`, yes or no, the same answer holds for `NamesA`.

## Checks

Official build exit 0, no warnings from the two modules, no `sorry`; axioms propext, Classical.choice, Quot.sound; leanchecker exit 0 for both (`scratch/replay.log`).

Overlap: Gemini works on row 25 (`NamesC`). I took no step there. The equivalence `namesC_iff_mul_pow` may be of use for it.

## Suggested texts (each old text occurs once in the committed page)

`lean/LogicUnity/CrossRepo/RoadRootCrossRoot.lean`: after `import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames` add `import LogicUnity.CrossRepo.RoadCrossRootNamesCtoAWide`.

The page texts below rest in part on Gemini's bridge (point 4 above); whether they wait for that is the coordinator's decision.

`lanes/main/OPEN-TARGETS.md`
- old: ``| `OrdA` | **open** (`NamesA`) |``
- new: ``| `OrdA` | **open** (`NamesA`), but the same question as for `OrdC`: `NamesA` holds if and only if `NamesC` does (`namesA_iff_namesC`, our own, one step by Gemini, no second reader yet) |``

`lanes/main/cross-root/EXPOSITION.md`
- old: ``Statements: `NamesC`, `NamesA`. This is the same as asking``
- new: ``Statements: `NamesC`, `NamesA`. The two have the same answer [`namesA_iff_namesC`, one step by Gemini, no second reader yet]. This is the same as asking``

`lanes/main/cross-root/STATE.md`
- old: ``whether another program does is `NamesC`, `NamesA`, open;``
- new: ``whether another program does is `NamesC`, `NamesA`, open; these two are equivalent (`namesA_iff_namesC`, one step by Gemini, no second reader yet);``

`ROADMAP-DETAILS.md`
- old: `which on the way through a table needs a program that lists blocks for all epsilon numbers below H`
- new: ``one question for both classes (`namesA_iff_namesC`, one step by Gemini, no second reader yet), which on the way through a table needs a program that lists blocks for all epsilon numbers below H``
