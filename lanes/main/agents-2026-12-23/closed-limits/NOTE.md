# closed-limits: the theorems on one measure for δ that is not ample

23 December 2026, Claude lane (Opus 5.6). Continues `../level-stages/NOTE.md`, section 7. Grades: [Lean] is in a library module, [hand] is argued here only, [open] is not decided. One measure only; nothing on consistency strength.

| Module (`lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitLim…`) | Content |
|---|---|
| `Pair` | `closed_opow`, `limC_iff`, `ample_iff`, `limC_not_ample` |
| `Slow` | the hierarchy T computed slowly: `T_near`, `cod_mem`, `no_number` |
| `Ample` | `not_ample`, `same_sets_iff`, `number_iff`, `limC_fails`, `add_omega_fails` |
| `Measure` | `tuples_mem`, `NormalAt.isMeasure`, `exists_flip`, `converse_numbers` |

*Notation.* T N b (b an ordinal) is the numbered hierarchy of sets of ordinals over a family N; "X has a number below δ" means X = T N b for some b < δ. L_δ[N] is the usual hierarchy (`Lev (cls N) δ`). V is a family of subsets of κ. `NormalAt V κ δ`: V is a normal measure on κ for the sets and functions in L_δ[V]. `IsMeasure`: the same for the sets and functions with numbers below δ.

## 1. Weak points, first

- **The counterexample is a family N of sets, not a normal measure.** `not_ample` constructs N as a code of a slowly growing hierarchy. For a normal measure V, the failure of `normalAt_iff` is proved only under the hypothesis that some subset of κ in L_δ[V] has no number below δ (`exists_flip`). That such a subset exists for δ = ω^(ω^(κ+ω)) is a sketch [hand] (section 5).
- **The later theorems are not refuted for closed limits.** `set_iterate`, `iterated_ultrapower`, `iterated_compare` and `stage` are stated with `Ample δ`, and their constructions go through `normalAt_iff`. For other δ this proof stops. Whether a version with products formed directly from the functions in L_δ[V] is true is [open].
- "Ample is necessary" means: necessary for the statement about **all** N. For one fixed N, or for V a measure and δ ≥ κ⁺, a δ that is not ample may still have numbers for all its sets. Not examined.

## 2. Which δ are closed, closed limits, ample [Lean]

| Condition | Equivalent | Least example |
|---|---|---|
| `Closed δ` (`closed_opow`) | δ = ω^(ω^a), a > 0 | ω^ω |
| `LimC δ` (`limC_iff`) | δ = ω^(ω^a), a a limit | ω^(ω^ω) |
| `Ample δ`, δ > 0 (`ample_iff`) | ω^δ = δ, an epsilon number | ε₀ |

So there are closed limits that are not ample above every ordinal a, for example ω^(ω^(a+ω)) (`limC_not_ample`). In every theorem that assumes `Ample δ` one can read "δ is an epsilon number".

## 3. The step with sets needs exactly an ample δ [Lean]

- **`same_sets_iff`.** Let δ be closed. Then δ is ample iff for every family N the sets T N b, b < δ, are exactly the bounded sets of ordinals in L_δ[N].
- **`number_iff`.** Let δ be closed. Then ω^δ = δ iff for every N every set of ordinals from a level below δ has a number below δ.
- **`limC_fails`.** Above every ordinal there is a closed limit δ, a family N of subsets of some P < δ, and a set X of ordinals ≤ P in L_δ[N] that has no number below δ.
- One half needs no ampleness: for closed δ every T N b, b < δ, is in L_δ[N] (`number_mem`).

*Reason.* L gets one step of definability at each ordinal. T gets only finitely many operations between a limit ordinal and the next limit, and each operation takes the number of its operand to about its square. So for a closed δ that is not ample, N can be chosen so that all of T below δ is coded by a subset of P in L_δ[N], and the diagonal set of the code has no number (`no_number`).

## 4. The theorems for a closed limit δ

| Theorem | For `LimC δ` |
|---|---|
| `same_sets`, `number` | false for some N [Lean, `same_sets_iff`, `limC_fails`]; numbers → sets holds for every closed δ [Lean] |
| `normalAt_iff`, → | **holds** [Lean, `NormalAt.isMeasure`]: normal for the sets of L_δ[V] implies normal for the sets with numbers |
| `normalAt_iff`, ← | fails if a subset of κ in L_δ[V] has no number and V satisfies `IsMeasure` [Lean, `exists_flip`]; such a subset exists for δ = ω^(ω^(κ+ω)) [hand] |
| `iter_ample` | `iter_limC` in its place: the length of the iterate is again a closed limit (already proved). `iter_ample` now says: if δ is an epsilon number, so is the length of the iterate |
| `iter_sets`, `set_iterate`, `iterated_ultrapower`, `iterated_compare`, `stage` | not proved, not refuted [open]; the versions with numbers hold: `inner_iff`, `inner_initial`, `iter_limC`, `stage_limC` (already proved) |

- By `NormalAt.isMeasure` the versions with numbers apply to every V that is normal for the sets of L_δ[V], δ a closed limit. For `stage_limC` this is written out in `scratch/Ax.lean`: the iterate along I, if well-ordered, has as its length a closed limit.
- **`exists_flip`.** δ is a closed limit, V satisfies `IsMeasure`, X ⊆ κ is in L_δ[V] and has no number below δ. Then there is V' ⊆ V with `IsMeasure` and not `NormalAt`. *Proof:* take such an X in the least possible level and remove X and κ∖X from V. T never asks about X or its complement, so T stays the same; the levels up to that of X stay the same too, so X is in L_δ[V'], and neither X nor κ∖X is in V'.
- **`converse_numbers`.** So if `normalAt_iff` (←) holds at a closed limit δ for all V, then for every V with `IsMeasure` the subsets of κ in L_δ[V] are exactly those with a number below δ. This is the weakest condition on δ for `normalAt_iff` that I can state; ampleness implies it.

## 5. A subset of κ without a number, for V a measure [hand, sketch]

κ is infinite, δ = ω^(ω^(κ+ω)), V any family of subsets of κ. The ordinals μ₀ = κ, μ_{i+1} = pr 0 (μ_i + 1), with suprema at limits, reach δ after ω·ω steps. T below μ_{i+1} is given by one fixed first-order definition from T below μ_i (`T_near`) together with the questions whether T x ∩ κ is in V. So a code on κ of T below μ_i is constructed in finitely many further levels of L[V], and all of T below δ has a code on κ in a level not much above κ + ω·ω, hence below δ. The diagonal set of this code is a subset of κ in L_δ[V] and is not T b for any b < δ. Not written in Lean; I estimate 600–1000 lines.

## 6. δ that is not a closed limit [Lean]

**For δ = γ + ω, γ a limit, the step with sets fails for every N** (`add_omega_fails`): one of the 17 sets γ∖k = {x : k ≤ x < γ}, k ≤ 16, which are all in level γ + 1, has no number below δ. Reason: below γ + ω at most 16 numbers belong to sets that are unbounded in γ. The version with numbers does not start either, since δ is not closed under pairs. (The pairs of ordinals used in T have numbers up to about the square.)

Closed ordinals that are not limits of closed ones, such as ω^ω, are covered by `same_sets_iff`: they are not ample. For them the theorems on iterates with numbers are not proved, since they use a closed ordinal between any x < δ and δ.

## 7. Checks

- Official builds: `scratch/build-summary-1.log` … `-5.log`, each "Build completed successfully", EXIT 0. The last one contains all four modules.
- `scratch/Ax.lean`, `Ax.log`: 131 declarations in the four modules, axioms `propext`, `Classical.choice`, `Quot.sound` only. The file imports the other built `RoadCrossRootMainCoit*` modules (without `Agree`) together with the new ones, so there is no clash of names. My first `closed_iff` had the name of a theorem in `RoadCrossRootMainCoitLitUni`; it is now `closed_opow`.
- No existing module was changed. `lanes/main/track-a/EXPOSITION.md` is up to date on R₂-pairs (commit `dba0499`).

## 8. Proposed text for ROADMAP.md, row ONE MEASURE

In the column on the state, replace "missing are δ that is not ample, uniqueness for small δ, and two different κ" by:

> δ is ample iff it is an epsilon number (`ample_iff`), and for closed δ this is exactly what the step from sets to numbers needs if it is to hold for all families N (`same_sets_iff`, not audited). For a closed limit δ, a V that is normal for the sets of L_δ[V] is still normal for the sets with numbers (`NormalAt.isMeasure`), so the theorems with numbers apply; the converse fails as soon as one subset of κ has no number (`exists_flip`). Missing are iterated ultrapowers with functions in the structure for closed limits that are not ample, uniqueness for small δ, and two different κ

In the last column, "or a reason why it stops at ample ones" is answered for the present proof, not for the theorem itself.
