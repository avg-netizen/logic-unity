# Total UnitForest normalization in the existing epsilon-code algebra

Date: 2026-12-15. Source snapshot: `c062796b488a40bc631af6bd3835489e2b5a3cf1`.

## Verified milestone

`LogicUnity.CrossRepo.UnitForestNormalization.normalizeU` is a total executable
function from the existing `LogicUnity.TrackA.U` to the existing
`EffectiveSelfIndexedEpsilon.Code`. Its main theorem has no source-admission
premise:

```lean
normalizeU_spec (u : U) :
  (normalizeU u).Good ∧ eval (normalizeU u) = U.t u
```

The implementation reuses the established `Code`, `Good`, `less`, `power`,
`plus`, and their semantic proofs. It adds neither another normal-form datatype
nor another ordinal comparator. Every constructor `nil`, `child`, and `unit`
is covered, including transient units with an empty limit forest.

The source files are:

- `lean/LogicUnity/CrossRepo/UnitForestJEvaluation.lean`;
- `lean/LogicUnity/CrossRepo/UnitForestNormalization.lean`.

## The missing ordinal laws

The first module proves, for every ordinal base `a`, that `J 1 a` is an epsilon
number. If `z` satisfies the exact least-index law

\[
\forall y,\quad a<\varepsilon_y\iff z\le y,
\]

then `J_one_eq_eps_of_least` proves `J 1 a = ε_z`. The proof first bounds every
finite `J 0` iterate below `ε_z`, then uses normality of ordinal exponentiation
to show that their supremum is an epsilon number. The least-index specification
supplies the reverse inequality.

`J_ge_two_eq_J_one` proves the general base-replacement law

\[
2\le l\quad\Longrightarrow\quad J_l(a)=J_l(J_1(a)).
\]

This is a transfinite induction on the actual `J` hierarchy. At index two it
identifies the two shifted sequences of `J 1` iterates; successor indices use
agreement of their positive iterates; limit indices use the cofinal tail of
indices at least two. It does not assume monotonicity of `J` in its base.

Together with the existing `UnitRange.J_eps`, the result is

\[
1\le b\quad\Longrightarrow\quad
J_{1+b}(a)=\varepsilon_{z+\omega^b}.
\]

The theorem name is `J_add_one_eq_eps_of_least`.

## Executable next-epsilon index and evaluation

The new `nextEpsilonIndex` uses the existing code constructors:

| Code | Returned index code |
|---|---|
| `zero` | `zero` |
| `eps i` | `plus i oneCode` |
| `node e n r` | `nextEpsilonIndex e` |

For every good code `a`, `nextEpsilonIndex_spec` proves that the result is good
and, for every ordinal `z`,

\[
\operatorname{eval}(a)<\varepsilon_z
\iff
\operatorname{eval}(\operatorname{nextEpsilonIndex}(a))\le z.
\]

In the Cantor-node case, the existing `View.pow_le` and `View.lt_pow` establish
that the complete node lies below an epsilon number exactly when its head
exponent does. No bounded search or selected family of indices is used.

`evaluateJ` handles index zero by the existing addition and power operations,
index one by `nextEpsilonIndex`, and every larger index by the closed form
above. The auxiliary `predecessorIndex_spec` gives the exact decomposition
`eval l = 1 + eval (predecessorIndex l)` for good codes other than zero and one.
Finite indices lose one; infinite indices remain unchanged. All side conditions
and goodness of the result are proved in `evaluateJ_spec`.

Structural recursion on `U` then proves `normalizeU_spec`.

## Exact consequences on the whole source type

The following are universal kernel-checked results, with the hypotheses shown.

| Theorem | Consequence |
|---|---|
| `normalizeU_rank u` | `HasRankU u (eval (normalizeU u))`. |
| `normalizeU_less u v` | The existing executable `less` on the two normal forms returns true exactly when `U.t u < U.t v`. |
| `normalizeU_eq u v` | The output codes are syntactically equal exactly when `U.t u = U.t v`. |
| `normalizeU_surjective hc` | Every good existing code `c` is the output of some `u : U`. |
| `normalizeU_M h` | If `U.steps u ≠ 0`, then `normalizeU (U.M u) = normalizeU u` as code syntax. |
| `normalizeU_leaf u` | Deleting a final leaf subtracts exactly one from the normalized source value. |
| `normalizeU_E_lt h m` | If `U.Lim u`, then `less (normalizeU (U.E m u)) (normalizeU u) = true`. |
| `normalizeU_E_iSup h` | If `U.Lim u`, then `sup_m eval (normalizeU (U.E (m+1) u)) = eval (normalizeU u)`. |

Surjectivity uses the existing `eval_below_top` and `target_J_surjective`, followed
by uniqueness of good-code representations. Thus the complete UnitForest
source-value quotient is represented, rather than only a cofinal subfamily.
Its range is the already established interval below `veblen 2 0`.

## Gemini memo disposition and transient correction

The memo `_Inbox/gemini/logic-unity/processed/2026-12-15-rn-unitforest-transient-normalization-and-call-closure.md` proposed the needed
`J` laws and a separate `Term/NF` implementation. Its `J` prerequisites and total
UnitForest-normalization claim now have the proofs above, using the established
code algebra instead. Its `PROVED` and `EXECUTED` labels were not proof inputs.

Its baseline power count is off by one when iteration starts from zero. The
focused gate certifies these literal output equalities by kernel-checked
simplification of the executable definitions:

\[
\begin{aligned}
\operatorname{normalizeU}(E_0(\operatorname{repeated}(0,0)))
  &=\operatorname{power}^{[3]}(0),\\
\operatorname{normalizeU}(E_1(\operatorname{repeated}(0,0)))
  &=\operatorname{power}^{[4]}(0),\\
\operatorname{normalizeU}(E_2(\operatorname{repeated}(0,0)))
  &=\operatorname{power}^{[6]}(0).
\end{aligned}
\]

In particular, at `m = 1` the value is `ω^(ω^ω)`, not `ω^ω`. These checks agree
with the corrected baseline count `2^m + 2`. Separate checks of positive bases
certify counts `2^m + 1`: the epsilon-zero base at `m = 0,1`, and the epsilon-one
base at `m = 1`. These finite formula checks are not presented as a new universal
closed-form theorem. The universal normalization, comparison, `M`, and `E` laws
already apply to all these terms and all other unit forests.

The memo's proposed level-one subgrammar theorem, generalized closed transient
formulas, and semantic V/W/B key extraction were not formalized here. A complete
literal `TermCall` closure theorem is also a separate target. The local author moved the memo into `processed/` during this continuation with a queued disposition; the subsequent verified disposition preserves these remaining claims and the original memo text.

## Verification

The two new modules were freshly compiled with Lean `4.32.0-rc1`, commit
`b4812ae53eea93439ad5dce5a5c26591c31cb697`. The main package pins mathlib at
`360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56`; the available Lineages checkout is
`e407174128c3402a5e756de92daca94259c95631`. Existing dependency artifacts were
reused; this is a focused source build, not a claim that every dependency was
rebuilt.

`lean/verification/i1/UnitForestNormalizationAudit.lean` passes with exit zero,
no warnings and no errors. It checks 18 required theorem interfaces, 12 typed
examples and eight concrete kernel-checked outputs. Its standard axiom gate
checks all 5,571 imported `LogicUnity` theorems transitively and permits only
`propext`, `Classical.choice`, and `Quot.sound`.

The persistent receipt is
`lean/verification/results/unitforest-normalization-20261215.json`, accompanied
by `unitforest-normalization-20261215.axioms.txt`. It records the source hashes,
compiler version, dependency revisions, commands and successful exits. No new
axiom, `sorry`, `admit`, or `native_decide` occurs in the implementation or gate.

## Scope and next precise obligation

This closes total normalization and value comparison on `UnitForest.U`.
It does not supply an original pure-R₂ code for every source rank, identify the
complete original canonical-value quotient, repair the proved failure of raw
target E-continuity, or prove literal `TermCall` closure outside the established
grammar. The next source-to-target obligation can now take an arbitrary good
existing epsilon code as input: construct an original valid pure-R₂ code with
the intended canonical-value index and prove the encoder's comparison and
limit-index contract. No additional UnitForest evaluator is needed first.
