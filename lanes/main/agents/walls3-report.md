# WALLS3: the relative wall-witness route on the pure side (Opus agent, 2026-12-18)

**Outcome: (c), with Lean.** The route does not prove `HardWallConverseN 3`. It stops at one
named step, and I proved in Lean, for every `n ≥ 1`, that this step is *equivalent* to
`HardWallConverseN n`. So the route gives a characterization of WALLS3, not a proof. No
threshold was raised and no tables were eliminated.

## Files

- `lean/LogicUnity/CrossRepo/Walls3OpusCoveringReflection.lean` (457 lines, new). Built with
  `lanes/main/lb.sh Walls3OpusCoveringReflection`: 0 errors, no `sorry`, no `native_decide`, no
  axioms declared. All 11 `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- This report.

No existing file was edited.

## Theorems (namespace `LogicUnity.CrossRepo.Walls3OpusCoveringReflection`; `rows` is any `presents (· ≤ n) false rows`, `1 ≤ n`, unless stated)

The definitions used below:
- `TopMinimal rows n U H`: `H` is the greatest element of the finite set `U`, and every
  `R_n`-covering of `U` (`IsCoveringN`: order and rows `1..n` preserved in one direction) sends
  `H` to something `≥ H`. This is the pure form of `RelWitnessed`.
- `CoverReflects rows n δ b`: every finite `X < δ` and `Y ⊆ [δ, b)` have an `R_n`-covering of
  `X ∪ Y` that fixes `X` and sends `Y` below `δ`. This is the right-hand side of the relative
  `rel1_spec`, read in the pure rows.
- `CoverRowOneN n`: let `δ > 0` be a limit of canonical values with `δ ≤ b ≤ coreBoundN n`. If
  `CoverReflects (canon (· ≤ n) false) n δ b`, then `canon (· ≤ n) false 1 δ b`.

| Claim | Status | Lean name |
|---|---|---|
| Witnessed is the same as being a canonical value: `H ∈ canonicalRange n ↔ ∃ U, TopMinimal rows n U H` | [Lean] | `mem_canonicalRange_iff_witnessed` (also `posMin_iff_witnessed`, `topMinimal_of_posMin`, `posMin_of_topMinimal`) |
| The witness argument, pure version. If the values are cofinal below `δ > 0` and none lies in `[δ, b)`, then `CoverReflects rows n δ b` | [Lean] | `coverReflects_of_cofinal_posMin` |
| If every hard wall below `b` is a value and the values are cofinal below `δ`, then `CoverReflects δ b → rows 1 δ b` | [Lean] | `rowOne_of_coverReflects` |
| At limits of values, `rows 1 δ b → CoverReflects δ b` | [Lean] | `coverReflects_of_rowOne` |
| A hard wall `H` that is not a value yields `δ = sup(values < H)` with: `0 < δ ≤ H`; values cofinal below `δ`; no value in `[δ, H]`; `CoverReflects δ (H+1)`; and `¬ rows 1 δ (H+1)` | [Lean] | `exists_coverReflects_of_not_posMin` |
| **`HardWallConverseN n ↔ CoverRowOneN n`** (every `n ≥ 1`) | [Lean] | `hardWallConverseN_iff_coverRowOneN`; at `n = 3`, `walls3_iff_coverRowOne_three` |
| `CoverRowOneN n ↔` (at limits of values below the core, `rows 1 δ b ↔ CoverReflects δ b`) | [Lean] | `coverRowOneN_iff` |
| `¬ HardWallConverseN n ↔` there exist a limit `δ` of values and a hard wall `H` with `δ ≤ H < coreBoundN n`, no value in `[δ, H]`, `CoverReflects δ (H+1)`, and `¬ rows 1 δ (H+1)` | [Lean] | `not_hardWallConverseN_iff` |
| `CoverRowOneN 1` and `CoverRowOneN 2` hold | [Lean] (from `hardWallConverseN_one/two`) | `coverRowOneN_one`, `coverRowOneN_two` |
| At a least non-value hard wall `H` (`IsLeastNonPosWall`), with `δ` as above: `δ` is `Min1`, `IsLh (rows 1) δ H` (so `δ` is the root of `H`), values are cofinal below `δ`, and `CoverReflects δ (H+1)` | [Lean] | `leastNonPosWall_root_shape` |

## Proof ideas

- **Witness argument** (`coverReflects_of_cofinal_posMin`). Choose a value `W` between `X` and
  `δ`, with witness `V` (a top-minimal set with top `W`). Among the coverings of `V ∪ Y`, take
  one, `f₀`, with the least top. The image `f₀(V ∪ Y)` is top-minimal, because composing
  coverings gives a covering. So that least top is a value. It is `< b`, so it is `< δ`. By
  minimality of `W` we get `f₀ W ≥ W`, so `f₀(Y)` lies in `(W, δ)`. `W` is a hard wall, so there
  are no rows between `X` and `Y` or between `X` and `f₀(Y)`, and the identity on `X` glues onto
  `f₀`. This is the relative proof's chain (pull below the root, then translate above `X` by a
  minimal point), with "take a least covering of a value's witness concatenated with `Y`" doing
  the pull and translation in one step.
- **Equivalence.** For ⇐, take a non-value hard wall `H < coreBoundN n` and form `δ` as in
  `RnSignedWallLemma.hardWall_subset_signedMinSet`, using `P = canonicalRange` in place of `S`
  (`0 ∈ P` and `P + 1 ⊆ P`). Then `CoverReflects δ (H+1)` holds, `CoverRowOneN` gives
  `rows 1 δ (H+1)`, and that contradicts the hard wall. For ⇒, use
  `reflect_of_cofinal_signedMin`. A signed minimum `W ∈ [δ, b)` is a hard wall below the core,
  hence a value. Apply `CoverReflects` to its witness, split at `δ`. This moves its top below
  `δ ≤ W`, contradicting top-minimality.

## Where the route stops, and what in the brief was off

1. **The worry about the code notion is unfounded.** [Lean] `valueIs` is defined by `covers`,
   which preserve the rows in one direction only. So a covering-minimal finite witness is exactly
   a code value (`mem_canonicalRange_iff_witnessed`; compare `DotWallsPositiveCode`, A-R1470). No
   isomorphic or signed least copy is involved, and the minimal covering image is a witness of its
   own top.
2. **The step that actually fails is the refutation, not the code.** In the relative setting,
   `rel1` is *defined* by the covering condition (`DotAnswerCoreWallRelative.rel1_spec`:
   `rel1 ρ a b ↔ a ≤ b ∧ Pull …`). So `¬ K ≤₁ W+1` directly provides `X, Y` with no covering
   copy, and the final `bad ⟨…⟩` in `relWitnessed_wall` contradicts that. Pure `rows 1` is
   `Σ₁`-elementarity with negated atoms. Refuting `K ≤₁ W+1` therefore gives a *signed*
   configuration, and the composite of covering, pull and translation is only a covering, so it
   preserves only the positive part. The pure statement that would close the gap is
   `CoverRowOneN`. [Lean] It is equivalent to `HardWallConverseN n` itself, so the route cannot
   do better.
3. **At the least counterexample, the obstruction is sharp.** [Lean,
   `leastNonPosWall_root_shape`] Every other hypothesis of the relative argument holds there:
   - the root `δ` is `≤₁`-minimal;
   - `H` is its greatest reach;
   - minimal translation points (the values) are cofinal below the root.

   No successor-type root occurs, so the separate case the brief anticipated does not arise.
   Yet every finite `X < δ`, `Y ⊆ [δ, H]` has a covering copy below `δ`. So the refuting set for
   `δ ≤₁ H+1` must be signed, and no covering witness of `H` can come from that refutation.
4. **The brief's rough description of "witnessed" omitted one condition.** It said "every
   covering sends `W` to something `≥ W`". For pure rows this is enough only together with "`W`
   is the greatest element of the set" (`TopMinimal`). With both conditions it coincides exactly
   with `PosMinSet` [Lean].
5. **I found no errors in A-R1448, A-R1470 or A-R1528.** `not_hardWallConverseN_iff` makes the
   roadmap's "settles either way: a signed table whose first occurrence no positive demand
   explains" precise. A counterexample is exactly a point where covering reflection and row one
   disagree, at a limit of values, on an interval `[δ, H]` that ends at a hard wall.

## Next step

The open statement is now a single law, uniform in `n`:

> **Covering characterization of pure row one at limits of values below the core:** if `δ` is a
> limit of canonical order-`n` values, `δ ≤ b ≤ coreBoundN n`, and every finite `X < δ`,
> `Y ⊆ [δ, b)` has an `R_n`-covering copy fixing `X` with `Y` below `δ`, then `δ ≤₁ b`.

By `leastNonPosWall_root_shape`, it is enough to prove this at `b = H + 1`, where `δ` is the root
of a least non-value hard wall `H` and `rows 1 δ H` already holds. For `n = 2` it follows from
Carlson's isominimal theory (`everyFinsetHasIsoCopyN_two`). For `n = 3`, a proof needs a reason
why, at such a `δ`, minimal coverings of configurations in `[δ, H]` add no rows. That is the
"pointwise-least covering is an isomorphism" property (`EveryFinsetHasIsoCopyN`, A-R1528/A-R1586),
needed only on `[δ, H]`. [paper] I see no way around this: positive facts never force negative
ones (a covering can always add relations), so a negative fact in a pure configuration can only
be recovered from the *minimality* of a copy. I recommend attacking that localized
isominimality on `[δ, H]` directly, or building a signed configuration there whose positive part
is covering-reflected (a counterexample). I do not recommend more transport of relative
arguments: any argument that only uses coverings stops at `CoverRowOneN`.
