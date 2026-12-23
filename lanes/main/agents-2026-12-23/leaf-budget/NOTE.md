# CROSS-ROOT: a leaf budget computed from the tape, and the recursive class is decidable

23 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2345-claude-opus56-leaf-budget`.
Modules `RoadCrossRootLeaf{Count,Nav,Digits,Path,Tree,Run,Ex}`. **CROSS-ROOT itself stays open.**

## 1. The result [Lean]

The number `n` of a `leaf`, `sm` or `ovr` node is fuel for `pathLeaf epsStep n`: a run of the navigator
`navT` to the tape, then the digit descent `digitsOf` from the next chain root. Both have a bound in
the number of rows.

    validBound L = (L+1) * (2^(L+3) * (L+4))^L      tapeFuel L = 2*validBound (L+2) + L + 3
    rowsFuel L = tapeFuel (L+3)                     budget U = rowsFuel U.length

- **`treeBase_iff`**: `TreeBase U ↔ (treeD (budget U) U).isSome = true`, for every `U : Pat`.
- **`treeD_budget`**: `treeD (budget U) U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D`.
- `smallG_enough`, `leafG_enough`: if `U.length ≤ L` and the leaf reader answers at any `n`, it gives the
  same answer at `rowsFuel L`.
- **`decTreeBase : Decidable (TreeBase U)`**, by a run of `descT`; no classical choice of an answer.
- `descT : Pat → Option Desc` has no budget. `descT_iff`: it returns exactly the descriptions of the trees
  with the given rows; `descT_class`: it answers exactly on the class.
- `cmpT : Pat → Pat → Option Ordering` has no budget. `cmpT_spec`: on two tapes of the class it answers,
  and the answer is the order of the ranks. `cmpT_class`: it answers on no other pair.

There are no support hypotheses: `Jumps epsStep` is the theorem `epsilon_jump`.

## 2. The proof

- `LeafCount`: at most `validBound L` valid tapes have length at most `L`. **This is Gemini's** (section 1 of
  `GeminiCrossRootNavFuelBounds`), repeated with its proof since that file is not a library module.
  The bound for `navT` was also proved first there (`navT_bounded`, `endpointE_bounded`); `LeafNav` has a
  shorter proof with a slightly larger number. The digit descent was named there as not covered.
- `linear`: of two tapes in the cone of a root, the one of larger rank reaches the other.
- `over_child`: if `P` reaches `X ≠ P`, every prefix of a child of `P` with more rows than `X` reaches `X`.
- For the digits of the rank of `X`: each searched index is at most `X.length+1` (`dstep_enough`); a tape
  at which a call is made has at most `X.length+2` rows (`short_state`); these tapes are different, and
  no two cuts are consecutive (`cut_once`). Hence `digitsOf_enough`.
- `Tr.re B` puts `B` in all leaves. The step `s` that marks a row or closing does not show in the rows and
  can be longer than the tape, so it is replaced by a step of the word with the same key (`Wd.pick`).

## 3. Runs

`budget U` cannot be the length of a list, and `pickT` goes through `List.range` of its fuel, so `treeD` at
this budget does not run as written. `treeT` is the same reader with a bounded search (`treeT_eq`:
`treeT U = treeD (budget U) U`), and `descT` tries the fast reader `treeF 60` first.

[computation], interpreter, one run each: `budget` of `[nodeRow 3 4]` is about 2.5e23; that of `mixT`
(46 rows) has 3056 binary digits. `descT` answers on `mixT` in 0.3 s, `letT` 4.5 s, `betT` 10 s, `overT` 1.1 s;
`cmpT` on `mixT`, `letT` in 5.2 s. On these four tapes (46, 54, 90, 46 rows) the answer
comes from the fast reader. Outside the class: `treeT` 55 ms on the seed without its last row, 1.4 s and 10 s
on the first 8 and 10 rows of the closing over one stage-0 step. `treeD 3` on the same 10 rows took 6 s, so the
size of the budget is not the main cost. The exact search did not finish in 60 s on the first 12 rows
(neither `treeT` nor `treeD 3`), nor `treeT` on `mixT`.

Kernel checked: `omega_out`, `seed_cut_out` (two tapes not in `TreeBase`), `mix_lt_let`.

## 4. What is not covered

- **No useful running time.** The bound is a bound on fuel. The exact search is slow from about 12 rows on, at
  small budgets too; so a negative answer on a longer tape is decided in principle only.
- No claim that the bound is near the least one.
- `cmpT` is for tapes `stem ++ U` with `U` in `TreeBase`. The wider closure `OrdZ` and `cmpZ` keep their
  number: there the recursion depth is also fuel, and `backO` passes to the image of a transient call,
  for which no length bound was looked for beyond reading its definition.
- The names `treeC`, `nameZ` keep their budget.

Lake build of all seven modules: exit 0, 6271 jobs (`scratch/build-summary.log`). Axiom audit (`scratch/LeafAudit.lean`): 29 of 29 only `propext`,
`Classical.choice`, `Quot.sound`.
