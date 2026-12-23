# One relation for `covP` and `covW` on `OrdP`

New modules `RoadCrossRootWqoZ{scr,note,mix,cov,tree,low}`. No existing module was changed.

**Answer: yes. `covP` implies `covL` on `OrdP`. So `covL` contains both `covP` and `covW` there, is monotone for the ranks and a well-quasi-order.**

`covL` (module `WqoLow`): the embedding of the terms of the ranks, where an embedding may go into the parameters of an epsilon number, and ε₀ embeds in the seed `C`.
`covOne P Q p q` is `covL` for `p : OrdP P`, `q : OrdP Q`.

## 1. The right side of `covP_covL_iff` [Lean, `WqoZtree`]

- **`letter_ok`**: `LetterOk D E` for all `D E : Ix` with `Att D.d` and `Att E.d`: if `Tr.le (treeW D) (treeW E)`, then the point of `D` embeds in that of `E` (`At.hl`).
- **`covL_of_covP`**: for all `p : OrdP P`, `q : OrdP Q`: `covP P Q p q = true → covL P Q … = true`.

Proof, in the order of the modules:
1. `WqoZscr`, `read_lean`: `Mixed.shape` keeps parts of exponents that the lean script leaves out. If the lean script has no waste (`Cl`), both agree up to dead parts.
2. `WqoZnote`, `cnf_read`; `WqoZmix`, `script_read`, **`mix_read`**: if the plain tape of the compiled expression of a legal diagram is as long as the tape of the diagram, its shape is, read literally, this expression.
   The upper bound for the length was `leanE_len`; here equality in it is analysed.
3. `WqoZcov`, **`leaf_read`**: whatever diagram the parser returns on the plain tape of a good expression `w`, its shape is read as `w`. **`shape_ll`**: on such shapes the covering `Four.Emb` implies `Tm.ll`.
4. `WqoZtree`, **`tree_hl`**: induction over the expression on the right; words by `word_ll`, `in_word`. `low_not`: a tree over ε₀ embeds in no tree of an expression. `mk_hl`: `x ↦ ε_x` is monotone for `Tm.ll`;
   the new clause is needed exactly for `x = 0` against the seed.

## 2. One theorem [Lean]

**`covL_joins`**, for tapes of `OrdP`: `covOne` contains `covP` and `covW`; is reflexive and transitive; every infinite sequence has `i < j` with `covOne (f i) (f j)`; `covOne P Q` implies rank P ≤ rank Q; both directions hold exactly for equal ranks.

## 3. How far it is from the order of ranks [Lean, `WqoZlow`]

| Rank `y` of the second tape (the one that is to be the larger) | |
|---|---|
| `y < ε_1` | `covL = covW = covP` (`covL_low`) |
| `y < C` | `covL = covW` (`covL_below`, on all of `OrdW`) |
| `y = ε_1` | `covL` and not `covP`, ranks 1 and ε_1 |
| `y = C` | `covL` and not `covW`, ranks ε₀ and C |

- So `both_low` does not extend: ε_1 and `C` are the least ranks where `covL` differs from `covP` and from `covW` (`covL_sharp`).
- **The least antichains are the same.** Two incomparable tapes of `OrdW` have a rank from ω on (`two_leastL`; reached by 2 and ω), three have one from ω·2 on (`three_leastL`). For every k there are k+1 pairwise incomparable tapes with ranks below ω·(k+1) (`anti_tapesL`).
- **`small_e0`**: no rank x with 0 < x < ε₀ is below ε₀ or below `C` in `covL`; so 1 and ε₀ are incomparable (`one_e0`). In contrast 1 is below ε_1. This is a gap of the definition, not of the ranks: a clause "a term without epsilon numbers embeds in every epsilon number" would also be monotone [hand: such a rank is below ε₀]. Whether the relation with this clause is transitive is not checked here.

## 4. `NestEmb` [Lean, `nest_covL`]

`NestEmb` (note `cone-wqo`) compares rows and is known to be monotone only for tapes of the chain cones of rank below `C`, and a well-quasi-order below each θ < C; `covL` compares the terms of the ranks and has no such bound, but needs the ranks as terms.
Neither contains the other where both apply: 2 and ω² are related by `covL` only, ω² and ω^ω by `NestEmb` only (2 and ω are incomparable in `covL`); all these tapes lie in a chain cone and in `OrdP`. [Audit 17: `nest_covL` says it only for all proofs that they lie in `OrdP`; that they do is `mx_in` and `pw_in`, put together in `../audit-17/scratch/Olds.lean`.]

## Not covered

- `covP` is defined on `OrdP` only; nothing is said about an extension of the trees to `OrdW`.
- The converse of `letter_ok` is false (`covL_not_covP`); for which epsilon numbers it holds is not described.
- Whether a relation read off the rows contains `covL` or `NestEmb` above `C`: open.

## Build

`build.sh` for `RoadCrossRootWqoZlow` (it imports the others): see `scratch/build-summary.log`. Axioms of 19 theorems (`scratch/Ax.lean`): at most `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
