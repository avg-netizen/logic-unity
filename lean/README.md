# Logic Unity — Lean 4 Package

Lean 4 (`leanprover/lean4:v4.32.0-rc1`) formalization package for `projects/logic-unity`, wired directly to the prebuilt local packages from `logic-lineages` and `logic-lineages-papers` (no Mathlib download or rebuild required).

## Prebuilt local imports already wired in

1. **`r1Calculator`** (`projects/inverse/logic-lineages-papers/04-pure-r1-calculator/lean`):
   - `R1Calculator.Ordinal`: `ONote`, `principalSum` ($P(\gamma)$), `endpoint` ($\mathrm{lh}(\alpha)$), `endpoint_nf`, `principalSum_repr`.
   - `R1Calculator.Patterns`: finite $R_1$ diagrams (`PatternData`, `Covering`, `InducedEmbedding`).
   - `R1Calculator.Correctness` / `R1Calculator.Carlson`: verified pure $R_1$ semantics (`PureR1.R1_iff_global`, `PureR1.endpoint_semantic`, `PureR1.endpoint_isGreatest`).
2. **`originalProblems`** (`projects/inverse/logic-lineages/lean`):
   - `OriginalProblems.Patterns`: multi-order resemblance `presents`, `rows k a b` ($R_1, R_2, R_3, \dots$), `pattern`, `covers`, `valueIs`, `ii3`, `ii6Core`, `ii7Core`.
   - `Proofs.III25.DyadicLD` & `Proofs.III25.DyadicRecurrence`: verified dyadic Laver tables `value (2^e) a b`, `value_range`, `dyadic_left_distrib`, `dyadicPeriod`, `SourceUnbounded` (the exact Dougherty–Jech hypothesis "$A_\infty$ is free").
3. **`mathlib`** (`360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56`, symlinked from `projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/`).

## Build

```bash
cd projects/logic-unity/lean
lake build
```

Target a single module for fast iteration:
```bash
lake build LogicUnity.TrackA.Foundations
```

### Optional pure order-two comparison

The focused target `LogicUnity.CrossRepo.RnSignedCore313` uses the existing Lineages checkout and a sibling checkout of [alexander-open-problems-results](https://github.com/avg-netizen/alexander-open-problems-results/tree/b691bdd6d9198216f557ff0f2db351cef1cb0951) under `projects/inverse/`. Lake reads the selected Carlson and Wilken sources from `alexander-dissertation-lean` and builds them in Unity's own package. The explicit roots in `lakefile.toml` limit this library to the selected transitive imports. The target is separate from the default umbrella and CI audit.

From `projects/logic-unity/lean` run

```bash
python3 verification/i1/check_313_sources.py
lake build Alexander313 LogicUnity.CrossRepo.RnSignedCore313
lake env lean verification/i1/Rn313Audit.lean
lake env lean verification/i1/RnSignedCore313Audit.lean
```

The [scope and proof guide](../tracks/A-reflection-algebra/notes/I1-RN-CARLSON-313.md) explains both converses below Carlson's core bound and the computable comparison of unmarked least maxima for all valid pure two-row codes.

## Conventions

- **Zero `sorry` in `LogicUnity`.** Open universal conjectures are stated as `def ...Target : Prop` in `Targets.lean` files, and proved in separate `Proofs*.lean` modules with `#print axioms`.
- **Standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`). Do not use `native_decide` on universal claims.
- **Keep `logic-lineages` and `logic-lineages-papers` read-only**—never edit upstream packages.

## Track C status (round C-R08, 2026-12-09)

Proved, standard axioms only (`#print axioms` at the end of each file):

| Lean name | File | Statement |
|---|---|---|
| `cert47_runs` (no axioms) | `TrackC/Derivation.lean` | the 146-step derivation `◁202▷ →⁺ ◁20202▷`, replayed by `decide` |
| `cert47_uses` | `TrackC/Derivation.lean` | every one of the eleven rules is applied on it |
| `theorem_S` | `TrackC/ProofsOrbit.lean` | every dimension, real entries: if the matrices of `0` and `2` have all diagonal entries ≥ 1, no rule is strict |
| `target_theoremU` | `TrackC/ProofsOrbit.lean` | `Target_TheoremU` |
| `dim2_natural` | `TrackC/ProofsOrbit.lean` | dimension 2, natural entries, no shape assumption: no rule is strict |
| `target_theoremP_false` | `TrackC/ProofsParikh.lean` | `¬ Target_TheoremP` (the target as first stated) |
| `theorem_P`, `theorem_P_no_strict` | `TrackC/ProofsParikh.lean` | corrected Theorem P: equality in every context with each symbol ≥ 16 times; no rule strict in every context |

Open targets: `Target_AllTriangular01`, `Target_Dim2General` (real entries).

## Track A status (round A-R10, 2026-12-09)

Proved, standard axioms only:

| Lean name | File | Statement |
|---|---|---|
| `not_lined_succ`, `target_LIN` | `TrackA/ProofsLIN.lean` | the relation `Lined` of `Targets.lean` is empty for `m ≥ 1`; `Target_LIN` holds vacuously |
| `lin_nat` | `TrackA/ProofsLIN.lean` | Lemma LIN with the corrected relation `LinedC`, on `ℕ`: `c + 2 ^ m ≤ tₘ` |
| `lin_crit` | `TrackA/ProofsLIN.lean` | Lemma LIN on any well-order: `2 ^ m` critical points in `[c, tₘ)` |
| `theorem_O`, `hasRank_unique`, `hasRank_iff` | `TrackA/ForestRank.lean` | Theorem O: on ordered forests in any listing order, Qi's rank recursion (successor / supremum of `E(m)`, `m ≥ 1`) has the unique value `o F = Σ ω ^ o(children)` |
| `iSup_PhiW`, `iSup_PhiW_fund`, `rank_PhiW` | `TrackA/TowerE.lean` | the expansions of the fundamental sequence of `p_ep` have ranks with supremum `ε₀` (Mathlib's `ε₀`) |
| `target_theoremD_trivial`, `target_level2_trivial` | `TrackA/TargetAudit.lean` | two targets of `Targets.lean` are met by trivial instances |

Not formalized: that Qi's operations on patterns act on forests and mixed sequences as the
rules used here (Lemma M), the replacement theorem (Theorem R), Theorem J.

## Track A status (round A-R11, 2026-12-09)

| Lean name | File | Statement |
|---|---|---|
| `J`, `lt_J`, `J_mono`, `J_strict`, `J_iSup`, `J_add_one_pow` | `TrackA/IterJ.lean` | the iteration hierarchy `J 0 a = a + ω^a`, `J (l+1) a = ⨆ (J l)^[n] a`, suprema at limits; strictly inflationary, strictly increasing and continuous in the index |
| `theorem_J`, `hasRankU_unique`, `hasRankU_iff` | `TrackA/UnitForest.lean` | Theorem J: on unit forests (children and units, units nested in limit forests) Qi's rank recursion — successor, transient step, supremum of `E(m)` for `m ≥ 1` — has the unique value `t`, the valuation built from `J` |
| `rank_pEp` | `TrackA/UnitForest.lean` | Theorem E: `HasRankU pEp ε₀` |
| `rank_lt_phi20` | `TrackA/UnitBound.lean` | every rank of a unit forest is below `veblen 2 0` |

Open target: `Target_J_surjective` (every ordinal below `veblen 2 0` is such a rank).
Not formalized: Lemma M and Theorem R (Qi's operations act on these types as the rules).

## Track A status (round A-R12, 2026-12-09): the level-one bridge

| Lean name | File | Statement |
|---|---|---|
| `ofUp`, `o_ofUp`, `rank_ofUp` | `TrackA/BridgeLevel1.lean` | an upstream ordered forest `G`, read as a pattern, has rank `G.weight` under Qi's recursion, uniquely |
| `bridge_level1` | `TrackA/BridgeLevel1.lean` | for every ordered forest `G` and normal cut `σ`: rank `γ = G.weight`; the greedy labels realize `G` in `R₁` above `σ`; every realization above `σ` reaches at least `σ + P(γ)`; the greedy one reaches exactly `σ + P(γ)` |
| `bridge_canonical` | `TrackA/BridgeLevel1.lean` | Theorem D: for a normal notation `γ`, the canonical forest has rank `γ` and least extent `σ + P(γ)` |
| `extent_of_rank` | `TrackA/BridgeLevel1.lean` | a forest pattern of rank `γ` has least extent `σ + P(γ)` |
| `realizes_iff_R1`, `bridge_level1_semantic` | `TrackA/BridgeSemantic.lean` | the same with the semantic Σ₁-elementarity relation `PureR1.R1`, for realizations below a notation |

The reflection-side facts are upstream theorems of `R1Calculator` (`minimum_extent`,
`greedy_extent_eq`, `greedy_realizes`, `arithmeticR1_iff_R1_below`); this package adds the
application side and the join. Not formalized: Lemma M (Qi's operations on basic Laver
patterns act on forest patterns by the recursion used), and hence the link to
`Proofs.III25`.

## Track C status (round C-R09, 2026-12-09): real entries

| Lean name | File | Statement (every dimension, real entries, first diagonal entries ≥ 1, all rules weakly decreasing) |
|---|---|---|
| `cert73_runs`, `cert31_runs` (no axioms) | `TrackC/ProofsReal.lean` | `◁tf³1▷ →⁺ ◁tf⁶1▷` (309 steps) and `◁t1²▷ →⁺ ◁t1⁴▷` (144 steps), each using all eleven rules |
| `theorem_S_f`, `theorem_S_one` | same | if the matrix of `f` (resp. of the digit `1`) has all diagonal entries ≥ 1, no rule is strict |
| `theorem_marker_left`, `theorem_marker_right` | same | if the first row of `◁` (resp. the last column of `▷`) vanishes on the intermediate states, no rule is strict |
| `triangular_rmark_pos` | same | upper triangular and `▷` with positive diagonal: no rule is strict |
| `dim2_real_residual` | same | dimension 2: a strict rule forces middle diagonal entry < 1 for `f`, for `1`, for one of `0`/`2`, and positive entries `◁[0][1]`, `▷[1][2]` |

`Target_Dim2General` remains open inside that residual class.

## Track C status (round C-R10, 2026-12-09): real dimension 2 closed

| Lean name | File | Statement |
|---|---|---|
| `cert27_runs` (no axioms), `cert27_mem` | `TrackC/ProofsDim2Real.lean` | `◁000▷ →⁺ ◁00022▷` (27 reaches 251), 138 steps, all eleven rules |
| `col_two_ge`, `col_two_two_ge` | same | in the residual class, the last column of `D₂ D_▷` (and of `D₂ D₂ D_▷`) dominates the last column of `D_▷` |
| `target_dim2General` | same | **`Target_Dim2General`**: no matrix interpretation of dimension 2 with non-negative real entries and first diagonal entries ≥ 1 orients all rules weakly and any rule strictly |

Open targets: `Target_AllTriangular01`; real or natural interpretations of dimension ≥ 3
(natural dimension 3 is proved by hand in C-R07, not yet in Lean).

## Track A status (round A-R13, 2026-12-09): Theorem J complete

| Lean name | File | Statement |
|---|---|---|
| `J_one_eps`, `J_eps` | `TrackA/UnitRange.lean` | `J 1 (ε_ ζ) = ε_ (ζ + 1)`; closed form `J (1 + c) (ε_ ζ) = ε_ (ζ + ω ^ c)` |
| `right_decomp`, `eps_index_lt` | same | every positive ordinal is `ζ + ω ^ c` with `ζ` smaller; an epsilon number below `veblen 2 0` has index below itself |
| `target_J_surjective` | same | every ordinal below `veblen 2 0` is the valuation of a unit forest |
| `rank_range` | same | `(∃ x, HasRankU x α) ↔ α < veblen 2 0` |

Theorem J is thereby complete in Lean on the syntactic type. Still outside: Lemma M.

## Track C status (round C-R11, 2026-12-09): Theorem N for d = 3; end conditions

| Lean name | File | Statement |
|---|---|---|
| `sq_sq_ge_sq_dim3` | `TrackC/ProofsNatural3.lean` | 4×4 natural matrix, first entry ≥ 1, last row (0,0,0,1): A⁴ ≥ A² |
| `dim3_natural` | same | no natural interpretation of dimension 3 orients weakly with a strict rule |
| `theorem_right_col` | `TrackC/ProofsEnds.lean` | any dimension, reals: D₂·K ≥ K (K last column of D_▷) ⇒ no strict rule |
| `theorem_left_row` | same | any dimension, reals: L·D_f ≥ L and L·D_t ≥ L (L first row of D_◁) ⇒ no strict rule |

Not formalized: the general pumping lemma (all d), the characters lemma.

## Track A status (round A-R14, 2026-12-09): φ(2,0) as a limit of unit forests

| Lean name | File | Statement |
|---|---|---|
| `J_zero_eq`, `J_zero_of_omega_le` | `TrackA/Phi20Limit.lean` | `2 ≤ l → J l 0 = J l (ε_ 0)`; `ω ≤ l → J l 0 = ε_ (ω ^ l)` |
| `Lam`, `P` | same | limit forests built by "add a limit row carrying a unit with a copy of everything so far"; the unit forest with that limit forest |
| `iSup_Lam`, `iSup_P` | same | both suprema equal `veblen 2 0` |
| `phi20_limit` | same | `P (2^m)` has rank `t (P (2^m))` < `veblen 2 0`, monotone, supremum `veblen 2 0` |

`P (2^m)` is the expansion of the m-th term of the fundamental sequence of the pattern Φ₂
(notes A-R14). That identification — Lemma M″ and Theorem R′ — is by hand and by
execution, outside Lean.

## Track D status (round D-R01, 2026-12-09): seeded tables under neighbouring laws

`TrackD/Targets.lean` is the supervisor's file (definitions, two baseline constraints,
targets). `TrackD/ProofsSeeded.lean`:

| Lean name | Statement |
|---|---|
| `rd_seeded_eq_succ` | a right self-distributive seeded table is `a * b = a + 1` |
| `no_two_sided` | `N ≥ 2`: no seeded table is left and right self-distributive |
| `ld_rightId_impossible` | `N ≥ 2`: left self-distributivity + `a * 0 = a` is impossible |
| `target_twoSidedLD_impossible` | the supervisor's target (true for the reason above) |
| `target_medial_flat` | medial + right identity ⇒ addition mod N |
| `medial_column_zero`, `medial_determined` | a medial seeded table is determined by its column 0 |
| `IsFlat`, `flat_of_rd`, `flat_of_medial_rightId`, `flat_of_assoc_rightId` | `(a+1) * b = a * b + 1` holds in the three neighbouring classes |
| `ld_not_flat` | `N ≥ 2`: no left self-distributive seeded table is flat |
| `laver2_ld`, `laver4_ld`, `laver4_not_flat` | the Laver tables A₁, A₂ as witnesses |

Axioms: `propext`, `Quot.sound` (no choice).

## Track A status (round A-R15, 2026-12-09): the pair-limit step and the ladder

| Lean name | File | Statement |
|---|---|---|
| `J_mono_right` | `TrackA/PairLimit.lean` | `J l` is monotone |
| `gseq`, `gseq_isLeast` | same | value sequence of a pair limit; its supremum is the least fixed point of `ε` above the start |
| `pairLimit_zero`, `pairLimit_veblen` | same | supremum is `veblen 2 0` from below it; `veblen 2 β ↦ veblen 2 (β+1)` |
| `pl_succ`, `iSup_pl` | same | `k+1` successive pair limits give `veblen 2 k`; supremum `veblen 2 ω` |
| `Hier`, `Hier_closed` | same | hierarchy over a step `g` of a normal `f`: `Hier g c (f β) = f (β + ω ^ c)` |
| `ladder_level1`, `ladder_level2` | same | instances: `J 1` with `ε`; `pairStep` with `veblen 2` |
| `diag_veblen` | same | iterates of `c ↦ veblen o (ω ^ c)` from 0 have supremum `veblen (o+1) 0` |

These are statements about ordinals. That Qi's rank of patterns with pair limits follows
them is proved for one pair limit (A-R14) and conjectured beyond (LU-A-C6).

## Track D status (round D-R02, 2026-12-09): knowledge frames

`TrackD/ProofsFrames.lean`:

| Lean name | Statement |
|---|---|
| `frame_unconstrained` | the supplied `AlgebraicEpistemicFrame` is satisfied by anything |
| `collapse_right_degenerate`, `collapse_left_degenerate` | unconditional collapse along application makes all indices of a seeded table agree |
| `ElementaryFrame`, `elementary_ld_agree` | `K_{a*b}(a·φ) ↔ K_b φ`; with coherent action, both sides of the left law know the same `a·(b·ψ)` |
| `Invariant`, `selfFrame`, `selfFrame_coherent` | relations with `R (a*b) (a*c) ↔ R b c`; coherence of the self-frame is the left law |
| `ld_row_zero`, `ld_row_top` | seeded left self-distributive table: `0 * b = b`, `(−1) * b = 0` |
| `self_knowledge_trivial` | there every invariant relation is constant |
| `ld_not_cancellative` | and for `N ≥ 2` the table is not left cancellative |
| `eq_invariant_of_cancel`, `add_invariant_eq` | equality is invariant under left cancellation; e.g. on addition |

## Track A status (round A-R16, 2026-12-09): the fourth constructor and its range

| Lean name | File | Statement |
|---|---|---|
| `U2`, `H`, `t2` | `TrackA/LevelTwo.lean` | unit forests with `gen init pre post`; the level-two valuation |
| `Placed`, `PlacedL` | same | terms with `gen` only at the top level of a limit forest |
| `t2_ofU` | same | `t2` extends the valuation `t` of unit forests |
| `t2_lt_phi30`, `t2_surjective`, `t2_range` | same | `(∃ x, Placed x ∧ t2 x = α) ↔ α < veblen 3 0` |
| `t2_phi2`, `t2_psi2`, `t2_psiW` | same | values `veblen 2 0`, `veblen 2 1`, `veblen 2 ω` for the terms of Φ₂, Ψ₂, Ψ_ω |

Statements about the valuation. That Qi's rank of a placed pattern equals `t2` of its
term is proved for unit forests and for Φ₂ only (LU-A-C6).

## Track D status (round D-R03, 2026-12-09): stratified invariance

`TrackD/ProofsStratified.lean`:

| Lean name | Statement |
|---|---|
| `StratInvariant`, `AddInvariant` | `P (a * b) ↔ P b` for `a ∈ A`; `P (b + a) ↔ P b` for `a ∈ A` |
| `strat_additive` | seeded left self-distributive table, `A` kept by applications: the first implies the second |
| `additive_strat` | if `a * b ∈ b + A` for `a ∈ A`: the second implies the first |
| `flat_strat_iff` | on the associative seeded table with right identity they coincide |
| `dyadic_level_ideal`, `dyadic_level_fix` | upstream table `Proofs.III25.value (2^n)`: `2^k ∣ a → 2^k ∣ y ⋆ a` and `a ⋆ b ≡ b mod 2^k` |
| `laver4_evens` | the instance A₂ with the even indices |

Axioms: `propext`, `Quot.sound` (plus `Classical.choice` in the two upstream-language
lemmas, inherited). Not formalized: the identification of the upstream table with a
`SeededTable`.

## Track A status (round A-R18, 2026-12-09): the six-row pattern Σ₃

| Lean name | File | Statement |
|---|---|---|
| `useq`, `iSup_useq` | `TrackA/TransferLimit.lean` | `u₀ = 0`, `u_{j+1} = J (ω ^ u_j) u_j`; supremum `veblen 2 0` |
| `Items`, `Q`, `t_Items` | same | the unit forests that the fundamental sequence of Σ₃'s end pattern expands to |
| `sigma3_limit` | same | `Q (2^m)` has rank `t (Q (2^m))` < `veblen 2 0`, monotone, supremum `veblen 2 0` |

That the fundamental sequence expands to `Q (2^m)` is Theorem R″ of the notes (hand
scheme, executed), outside Lean.

## Track D status (round D-R04, 2026-12-09): reductions; track closed

`TrackD/ProofsReductions.lean` (no axioms):

| Lean name | Statement |
|---|---|
| `IsTernaryLD`, `pairOp`, `ternary_iff_pairs` | ternary left self-distributivity ⟺ the left law for the operation on pairs |
| `ternary_of_binary_left`, `_right`, `_comp` | `a * c`, `b * c`, `a * (b * c)` are ternary left self-distributive when `*` is |
| `IsTwistedLD`, `twisted_id`, `twisted_iff_ld` | for a bijective endomorphism `σ`: the twisted law ⟺ the left law for `a * σ b` |

## Track C status (round C-R12, 2026-12-09): dimension 3 against the end conditions

`TrackC/ProofsDim3.lean`:

| Lean name | Statement |
|---|---|
| `escapeInterp`, `escape_weak`, `escape_example` | an explicit real interpretation of dimension 3, first entries 1, weakly orienting, violating both end conditions of `ProofsEnds` |
| `restrict`, `eval_restrict` | the interpretation of dimension 2 on the states other than `m`; evaluation commutes with restriction when nothing passes through `m` |
| `dim3_no_isolated_col`, `dim3_no_isolated_row` | if an intermediate state receives nothing, or sends nothing, no rule is strict |

## Track A status (round A-R19, 2026-12-10): Theorem J at level two

`TrackA/RankTwo.lean`:

| Lean name | Statement |
|---|---|
| `lt_Hier`, `Hier_iter_lt`, `Hier_idx_mono`, `Hier_strict` | the hierarchy over an inflationary step: inflationary, iterates below the next index, monotone and strict in the index |
| `H_zero`, `H_pos`, `H_succ`, `H_strict`, `H_iSup` | the operator `H` in its third argument: successor clause, strict monotonicity, continuity |
| `U2.steps2`, `U2.M2`, `U2.E2`, `U2.Lim2` | the operational rules on `U2` |
| `E2_facts`, `t2_M2`, `steps2_M2` | the valuation along the fundamental sequence and along a transient step |
| `HasRankU2`, `theorem_J2`, `hasRankU2_unique`, `hasRankU2_iff` | Qi's rank over the rules exists, is unique, and equals `t2` |
| `rank_phi2`, `rank2_range` | the term of Φ₂ has rank `veblen 2 0`; ranks of placed terms are exactly the ordinals below `veblen 3 0` |

Outside Lean: that Qi's operations on a placed pattern are these rules on its term
(executed on 102,500 patterns, `code/level2_terms.py`).

## Track C status (round C-R13, 2026-12-10): first entries; trim in every dimension

`TrackC/ProofsTrim.lean`:

| Lean name | Statement |
|---|---|
| `ColZero`, `mul_first`, `eval_first_cons` | if first columns vanish below the top, the first entry of a word is the product of the first entries of its letters |
| `first_entries_one` | then (first entries ≥ 1, weak orientation) the first entries of `f, t, 0, 1, 2` are 1 |
| `triangular_first_entries_one` | in particular for upper triangular interpretations |
| `restrictN`, `eval_restrictN` | restriction of a dimension-`n+1` interpretation to the states other than `m` |
| `NoStrict`, `no_strict_of_isolated_col`, `no_strict_of_isolated_row` | `NoStrict n` passes to dimension `n+1` interpretations with an intermediate state that receives or sends nothing |

Not proved: the triangular real dimension-3 statement.

## Track A status (round A-R22, 2026-12-10): Theorem J for transfer rows

`TrackA/RankOp.lean`:

| Lean name | Statement |
|---|---|
| `Hier_add`, `Hier_iSup` | `Hier (Hier g a) b = Hier g (a + b)`; continuity of `Hier g c` in `c` |
| `U3`, `U3.val3`, `U3.t3`, `U3.op3`, `U3.Ok`, `U3.OkF` | terms with a transfer marker; valuation of items and operator of a limit forest; well-formedness |
| `U3.steps3`, `U3.M3`, `U3.E3`, `U3.Lim3` | the operational rules |
| `lt_op3`, `op3_rep3`, `E3_facts`, `val_M3`, `steps3_M3`, `ok_M3`, `ok_E3` | the facts along the rules |
| `HasRankU3`, `theorem_J3`, `hasRankU3_unique`, `hasRankU3_iff` | for well-formed terms Qi's rank exists, is unique, and equals `t3` |
| `theta2`, `t3_theta2`, `rank_theta2` | `p_ep` with one transfer row has rank `veblen 2 0` |

Outside Lean: the dictionary between patterns and terms (executed on 47,211 patterns),
and the evaluation of `t3` as Veblen values beyond `veblen 2 0`.

## Track A status (round A-R23, 2026-12-10): the transfer family at every level

`TrackA/TransferValues.lean`:

| Lean name | Statement |
|---|---|
| `Hier_one`, `Hier_absorb` | `Hier g 1 x = ⨆ n, g^[n] x`; for `1 ≤ c`, `Hier g c (g x) = Hier g c x` |
| `D`, `S`, `S_isLeast`, `S_zero` | operators of `k` markers; `S k t` is the least fixed point of `veblen k` above `t`; `S k 0 = veblen (k+1) 0` |
| `D_succ_eq` | for `x ≥ 1`: `D (k+1) x = veblen (k+1) (β + ω ^ ω ^ x)` with `β ≤ x + 1` |
| `theta`, `rank_theta` | `p_ep` with `k` transfer rows has rank `veblen (k+1) 0`, every `k` |
| `sigmaEnd`, `rank_sigma` | the end pattern of Σ_{k+2} has rank `veblen (k+1) 0`, every `k` |
| `iSup_veblen_succ`, `transfer_ranks_cofinal` | these ranks are cofinal in `veblen ω 0` |

Not proved: every well-formed term has rank below `veblen ω 0`; the exact range.

## Track A status (round A-R24, 2026-12-10): the range of the transfer-row ranks

`TrackA/TransferBound.lean`, `TrackA/TransferRange.lean`:

| Lean name | Statement |
|---|---|
| `Hier_le_of_le` | a hierarchy over a pointwise smaller step is smaller (larger step monotone) |
| `Hier_S_eq`, `Hier_S_le` | `Hier (S k) c x = veblen (k+1) (β + ω ^ c)` for `1 ≤ c`, some `β ≤ x + 1`; a bound for every `c` |
| `diag_bound` | `Hier (S k) (c + ω ^ t) t ≤ Hier (S (k+1)) (c + 1) t` |
| `op3_bound`, `t3_lt_phiOmega`, `rank3_lt_phiOmega` | every well-formed term has value and rank below `veblen ω 0` |
| `forest_of_index`, `t3_surjective` | every ordinal below `veblen ω 0` is the value of a well-formed term |
| `rank3_range` | `(∃ x, Ok x ∧ HasRankU3 x α) ↔ α < veblen ω 0` |
| `Mid`, `Top`, `top_surjective`, `rank3_range_top` | the same for the terms of whole patterns |

Not in Lean: that the rules on terms are Qi's operations on patterns (executed).

## Track A status (round A-R25, 2026-12-10): fundamental sequences with supremum φ(ω,0)

`TrackA/OmegaPattern.lean`:

| Lean name | Statement |
|---|---|
| `markers`, `t3_markers` | a unit at an empty node with `n ≥ 1` transfer markers has value `veblen n 0` |
| `omegaSeq`, `rank_omegaSeq` | roots `r` (`t3 r < ω ^ ω`), then a root whose child carries that unit: rank `veblen n 0` |
| `iSup_veblen_nat` | along any `f` with `m ≤ f m`: `⨆ m, veblen (f m) 0 = veblen ω 0` |
| `sigmaOmega_limit`, `sigmaOneOmega_limit`, `thetaOmega_limit` | the three sequences of A-R25: ranks `veblen (2^m) 0` (resp. `2^m+1`), supremum `veblen ω 0` |

Not in Lean: that these terms are the terms of the fundamental sequences (executed,
`code/relocate.py`), and the patterns of limit type themselves (a limit row under a
transfer row is outside `U3`).

## Track A status (round A-R26, 2026-12-10): Qi's raw row operations

`TrackA/RawBLP.lean` (namespace `LogicUnity.TrackA.Raw`), `RawBLPVectors.lean`
(generated: `python tracks/A-reflection-algebra/code/lean_vectors.py`), `RawBridge.lean`:

| Lean name | Statement |
|---|---|
| `Pat`, `ap`, `copied`, `kind`, `case`, `E`, `comp`, `fullcomp`, `M` | Qi's Definitions 2.10–2.24 on lists of integer rows |
| `HasRankRaw`, `hasRankRaw_unique` | his rank (Definition 4.10) as a relation; it is functional |
| `RawBLPVectors` | 61 `decide` statements: the paper's worked examples; `blp.py` on 51 patterns; `pat` on 23 forests |
| `pat`, `case_node`, `E_pat` | Lemma M, rules 1–2: on forest patterns the raw operations are the forest operations |
| `raw_theorem_O`, `raw_rank_forest` | `HasRankRaw (pat x) α ↔ α = x.o` |
| `raw_rank_ofUp`, `bridge_level1_raw` | the level-one bridge with the rank on literal rows |

Not formalized: rule 3 of Lemma M and Theorem R (under `theorem_J`); Lemmas M′, M″
(under `theorem_J2`, `theorem_J3`, `rank3_range_top`).

## Track A status (round A-R27, 2026-12-10): transfer rows from the literal rows

`TrackA/RawTransfer.lean`, `RawRank3.lean`, `RawOmega.lean` (namespace
`LogicUnity.TrackA.Raw`), `RawTransferVectors.lean` (generated):

| Lean name | Statement |
|---|---|
| `enc3`, `pat3` | rows of a `U3` term in a context of three row indices; the pattern |
| `Shift`, `enc3_map`, `Estep_block3`, `Eiter_block3` | a block at the end is doubled by one round of `E` |
| `E_pat3`, `case_pat3_lim` | limit rule and case |
| `copied_block`, `apEntry_C`, `apEntry_T`, `copied_unit_nil`, `copied_unit_tr`, `copied_pat3` | the copies along a continuation row and a transfer row |
| `triv_enc3`, `good_pat3`, `M_of_triv`, `M_pat3`, `case_pat3_trans` | completion does nothing; transient rule and case |
| `raw_of_U3`, `raw_theorem_J3`, `raw_rank3` | `Top x → (HasRankRaw (pat3 x) α ↔ α = t3 x)` |
| `raw_rank3_range` | `(∃ x, Top x ∧ HasRankRaw (pat3 x) α) ↔ α < veblen ω 0` |
| `raw_rank_pEp`, `raw_rank_theta`, `raw_rank_sigmaEnd` | literal p_ep: ε₀; the families at every level |
| `raw_rank_sigma2/3/4`, `raw_rank_sigmaOmega` | literal Σ₂, Σ₃, Σ₄, Σ_ω: ε₀, φ(2,0), φ(3,0), φ(ω,0) |

Not formalized: Lemma M″ (generator rows); the relocation rule for every forest.

## Track A status (round A-R29, 2026-12-10): the transfer step iterated transfinitely

`TrackA/MarkerHier.lean`:

| Lean name | Statement |
|---|---|
| `Delta`, `DD`, `DD_nat` | one marker over `g`; the marker iterated `i` times over the start operator; `DD k = D k` |
| `lt_DD`, `DD_idx_mono` | expansive; monotone in the index |
| `FPc`, `closed_form`, `lfp_of_bounds`, `step_of_g` | common fixed points; `Hier g c x = veblen o (β + ω ^ c)`; the successor step |
| `DD_main` | limit `i`: `DD i t` is least in `FPc (1 + i) t`; otherwise `Hier (DD i) 1 t` is |
| `DD_limit_zero`, `marker_children_value`, `Hier_DD_one_zero` | `veblen l 0`; `veblen (ω ^ κ) 0`; `veblen (1 + i) 0` |
| `value_omega_omega`, `value_omega_succ`, `DD_self`, `DD_fixed`, `DD_lt_fixed` | `veblen ω ω`; `veblen (ω+1) 0`; `DD u u = veblen u 0`; closure at a fixed point |
| `pendSeq`, `gamSeq`, `pendSeq_succ`, `iSup_gamSeq`, `iSup_pendSeq` | the sequence of a pending copy is the tower; its supremum is `Γ₀` |

Not formalized: terms with marker children and their rank theorem (LU-A-C10, LU-A-C11).

## Track A status (round A-R30, 2026-12-10): Theorem J for marker forests

`TrackA/MarkerOp.lean`, `RankFour.lean`, `MarkerValues.lean`:

| Lean name | Statement |
|---|---|
| `MH`, `MH_one`, `lt_MH`, `MH_idx_mono`, `MH_strict`, `MH_add`, `MH_iSup` | the marker iterated `i` times over an operator; additivity and continuity in the index |
| `U4`, `val4`, `t4`, `op4`, `steps4`, `M4`, `E4`, `Lim4`, `Ok`, `OkF` | marker forests: terms, valuation, rules |
| `val_M4`, `steps4_M4`, `E4_facts` | the rules against the valuation |
| `HasRankU4`, `theorem_J4`, `hasRankU4_unique`, `hasRankU4_iff` | `Ok x → (HasRankU4 x α ↔ α = t4 x)` |
| `MH_start`, `rank_thetaOmega4`, `rank_omegaOmega4`, `rank_omegaSucc4` | `veblen ω 0`, `veblen ω ω`, `veblen (ω+1) 0` |
| `gamTerm`, `rank_tower`, `tower_cofinal` | the tower; ranks cofinal in `Γ₀` |

Not formalized: values below `Γ₀` for every term and surjectivity; pending copies; that
the rules are Qi's operations (executed, `code/level4_terms.py`).

## Track A status (round A-R31, 2026-12-10): the range of marker forests

`TrackA/MarkerBound.lean`, `TrackA/MarkerRange.lean`:

| Lean name | Statement |
|---|---|
| `SS`, `SS_isLeast`, `Hier_SS_le`, `Hier_SS_mono`, `diag_bound_ord` | next common fixed point below level `a + 1`; bounds for its hierarchy |
| `MH_mono`, `MH_le_of_le`, `MH_SS_le` | `MH (Hier (SS a) c) i t ≤ Hier (SS (a + i)) (c + i) t` |
| `gamma_bound`, `t4_lt_gamma`, `rank4_lt_gamma`, `rank4_sup` | values and ranks below `Γ₀`; supremum exactly `Γ₀` |
| `Wf`, `WfF`, `Kids`, `Top4`, `wf_ok` | whole-pattern terms |
| `kids_of`, `marker_forest`, `roots_index`, `pred_level` | building blocks |
| `wf_surjective`, `top4_surjective` | every ordinal below `Γ₀` is a value |
| `rank4_range` | `(∃ x, Top4 x ∧ HasRankU4 x α) ↔ α < Γ₀` |

Not formalized: pending copies (the seven-row pattern conjectured at `Γ₀`); raw rows for
`U4`; that the rules are Qi's operations (executed).

## Track A status (round A-R32, 2026-12-10): a pending copy; a term of rank Γ₀

`TrackA/RankFive.lean`, `TrackA/GammaPattern.lean`:

| Lean name | Statement |
|---|---|
| `U5`, `val5`, `steps5`, `M5`, `E5`, `Ok`, `OkF` | `U4` plus `trc l k` (a marker whose last child is a pending copy) |
| `theorem_J5`, `hasRankU5_unique`, `hasRankU5_iff` | `Ok x → (HasRankU5 x α ↔ α = t5 x)` |
| `op5_pendMarker`, `t5_pendUnits`, `rank_pendUnits` | the marker with only a pending copy is `s ↦ DD (ω ^ ω ^ s) s`; n units: `pendSeq n` |
| `t5_gammaUnit`, `rank_gamma5` | marker with a pending copy, then a leaf limit row: `Γ₀` |
| `gammaEnd`, `rank_gammaEnd` | the term of the end pattern of N(0) N(3) N(0) N(0) C(2,6): `HasRankU5 gammaEnd α ↔ α = Γ₀` |

Not formalized: the literal rows of these terms and Qi's operations on them (executed,
`code/level5_terms.py`); pending copies in other positions.

## Track A status (round A-R33, 2026-12-10): marker forests and Γ₀ from the literal rows

`TrackA/RawMarker.lean`, `RawMarkerM.lean`, `RawRank5.lean` (namespace
`LogicUnity.TrackA.Raw`), `RawMarkerVectors.lean` (generated):

| Lean name | Statement |
|---|---|
| `enc5`, `pat5`, `emb`, `pat4` | rows of a `U5` term; the pattern; marker forests of `U4` as `U5` terms |
| `Estep_block5`, `Eiter_block5`, `E_enc5`, `E_pat5`, `case_pat5_lim` | limit rule and case |
| `apEntry_K`, `copied_unit_nil5`, `copied_unit_tr5`, `copied_unit_trc5`, `copied_enc5`, `copied_pat5` | the copies along continuation, transfer and pending-copy rows |
| `triv_enc5`, `good_pat5`, `M_pat5`, `case_pat5_trans` | completion does nothing; transient rule and case |
| `Top5`, `Kids5`, `Wf5`, `WfF5`, `wf5_M5`, `wf5_E5` | whole-pattern terms, closed under the rules |
| `raw_of_U5`, `raw_theorem_J5`, `raw_rank5`, `raw_rank4` | `HasRankRaw (pat5 x) α ↔ α = t5 x` |
| `raw_rank4_range` | `(∃ x, Top4 x ∧ HasRankRaw (pat4 x) α) ↔ α < Γ₀` |
| `raw_rank_gammaEnd`, `raw_rank_gamma0` | the seven literal rows of N(0) N(3) N(0) N(0) C(2,6): rank `Γ₀` |

Not formalized: the relocation rule for every forest; generator rows; pending copies in
other positions. `lean/LogicUnity/Lanes/` holds unreviewed lane files and is not
imported by `LogicUnity.lean`.

## Track C status (round C-R14, 2026-12-10): real triangular dimension 3

`Lanes/AstraC/` (written by the lane `lanes/astra/C-triangular`, reviewed and imported):

| Lean name | Statement |
|---|---|
| `four_runs`, `path33mem` | derivations 3 → 5, 9 → 5, 9 → 17, 33 → 17 on the words ◁fᵏt▷; the last uses every rule |
| `gap_cubic`, `difference_cubic`, `difference_even_cubic` | the differences along ◁fᵏx▷ obey the cubic recurrence of the leading block of D_f |
| `dim3_no_strict_of_f_coefficients`, `dim3_f_upper_triangular` | no strict rule if s ≥ 0 and d ≥ 0; in particular if that block is upper triangular |
| `dim3_upper_triangular_real` | `I.IsUpperTriangular → (∀ σ, 1 ≤ I.mat σ 0 0) → I.WeaklyOrients → ∀ r, ¬ I.StrictlyOrients r` for `I : MatrixInterp 3` |
| `dim3_no_strict_of_minors`, `dim3_no_strict_of_determinant`, `dim3_strict_residual` | a strict rule forces s < 0 and d < 0 |
| `negative_example` | a weakly orienting interpretation with s = d = −1 |
| `Tri3.lean` | the marker-row route (partial) |

Not formalized: real dimension 3 in the region s < 0, d < 0.

## Track A status (round A-R34, 2026-12-10): pending copies up to Λ

`Lanes/AstraA/` (written by the lane `lanes/astra/A-pending`, reviewed and imported):

| File | Main statements |
|---|---|
| `Relative.lean` | `relative_main`: the induction of `MarkerHier.DD_main` over an arbitrary calibrated base (f, g) |
| `Pending.lean` | `push`, `diagonal`, `Calibrates`, `push_calibrates`; `scale n` = f_n, `action n` = g_n, `calibrates`; `markers`, `op_markers`, `raw_rank_rung` |
| `Sibling.lean` | `siblingOrdinal` = Λ, `sibling_formula`; `E_sibling`, `raw_rank_sibling`; `gamma_one_lt_sibling`; `raw_rank_gamma_nat` |
| `Boundary.lean` | `sibling_least`; `raw_rank_twoCopies`; `child_lower` |
| `Tail.lean`, `TailRange.lean`, `Saturation.lean` | `E_tail`, `TailTerm.rank_iff`, `tail_raw_range` (ranks exactly ≤ Λ), `raw_tail_exact` |
| `LimitAction.lean` | `limitAction_next`, `limitAction_step`, `lambda_zero` |
| `Seven.lean` | `raw_rank_seven`: N(0) N(3) N(3) N(0) C(2,6) has rank Λ |
| `U5Bound.lean`, `U5Range.lean` | `u5_raw_range`: `(∃ x, Top5 x ∧ HasRankRaw (pat5 x) α) ↔ α < Λ` |
| `ForestSuffix.lean` | `raw_forest_suffix`, `raw_beyond_sibling` |
| `Outer.lean`, `OuterValue.lean` | `copied_outer`, `rank_after_outer`, `rank_outer_leaves` |
| `Relocation.lean` | `relocation`: the relocation rule LU-A-E6 for every non-empty forest |
| `Named.lean` | `excluded`, `named_cases`, `E_bo`, `excluded_E_bo` |
| `CopyChild.lean` | `iter_heads`, `E_child`, `M_flat`, `rank_flat_iff` |

Not formalized: a rank theorem for pending copies with children or several under one
marker; any rank for p_BO or p_init; a three-place Veblen function.

## Track C status (round C-R15, 2026-12-10): the alternation principle in every dimension

`TrackC/ProofsAlternation.lean`:

| Lean name | Statement |
|---|---|
| `alternation` | U upper triangular with non-negative diagonal, v supported on the first m coordinates, g j = l·Uʲ·v: `(∀ j < m, 0 ≤ (-1)^j * g j) → (-1)^m * g m ≤ 0` |
| `triangular_alternation` | for `I : MatrixInterp d` upper triangular and words p, u, x, y: the same for g j = V(p uʲ x) − V(p uʲ y) and m = d |
| `triangular_alternation_sum` | the same for combinations Σ cᵢ·V(p uʲ xᵢ) with Σ cᵢ = 0 |
| `Ann`, `rolle_neg`, `rolle_nonpos`, `ann_alternation`, `ann_sq` | sequences annihilated by n factors E − λ, λ ≥ 0, cannot alternate at n + 1 increasing levels |
| `triangular_alternation_levels` | the alternation statement at arbitrary exponents k₀ < … < k_d |
| `triangular_no_strict_of_chain` | d + 1 derivations of alternating direction, the last replayed and using every rule, exclude a strict rule in triangular dimension d |
| `dim3_upper_triangular_real'` | the instance d = 3 with the four derivations of `Lanes/AstraC` |

Not formalized: any certificate for d ≥ 4 (none is known); the statement with different
prefixes (d + 2 terms); the spectral remark for general real dimension 3.

## Track A status (round A-R36, 2026-12-10): the single-arc translation

`TrackA/BridgeArc.lean`:

| Lean name | Statement |
|---|---|
| `leavesK`, `markersOf`, `shapeOrd`, `arcTerm`, `arcTermSucc` | one marker with e leaf children per exponent; the ordinal ω^e₁ + ω^e₂ + … |
| `op_markersOf` | the operator of the markers of es is `MH (op4 l) (shapeOrd es)` |
| `bridge_limit` | `IsSuccLimit (shapeOrd es) → HasRankRaw (pat4 (place4 (arcTerm es))) (veblen (shapeOrd es) 0)` |
| `bridge_succ` | `¬ IsSuccLimit (shapeOrd es) → HasRankRaw (pat4 (place4 (arcTermSucc es))) (veblen (1 + shapeOrd es) 0)` |
| `bridge_append_pos`, `bridge_append_zero`, `bridge_nil` | the cases by the last exponent |

`TrackA/BridgeGadget.lean` (uses `Lanes/AstraA/Pending.lean`, `Relative.lean`):

| Lean name | Statement |
|---|---|
| `markersOf5`, `gadgetTerm`, `gadgetTermSucc` | n bare pending markers, then ordinary markers of exponents es (then a limit row) |
| `bridge_gadget_succ` | `¬ IsSuccLimit (shapeOrd es) → HasRankRaw (pat5 (place5 (gadgetTermSucc n es))) (veblenWith (scale n) (1 + shapeOrd es) 0)` |
| `bridge_gadget_limit` | `IsSuccLimit (shapeOrd es) → HasRankRaw (pat5 (place5 (gadgetTerm n es))) (veblenWith (scale n) (shapeOrd es) 0)` |
| `bridge_gadget_zero`, `bridge_gadget_gamma0` | n pending markers and a limit row: `veblenWith (scale n) 1 0`; `Γ₀` for n = 1 |

Not formalized: the reflection side (patterns of resemblance and their ordinals).

## Track C status (round C-R16, 2026-12-10): general real dimension 3

`TrackC/ProofsDim3General.lean`: `Target_Dim3General`, `noStrict_three : NoStrict 3`,
`target_dim3General`, `dim4_no_isolated_col`, `dim4_no_isolated_row`.

`Lanes/AstraC2/` (written by the lane `lanes/astra/C-residual`, reviewed and imported):

| File | Main statements |
|---|---|
| `DigitBalance.lean` | `digit_balance`, `digit_eq_of_return` (every dimension) |
| `Components.lean` | `component_mul`, `component_charpoly`, `component_relations` (every dimension) |
| `RankPaths.lean`, `FullRank.lean` | nine replayed derivations; `strict_two_nonsingular`, `strict_all_nonsingular` |
| `Radix.lean`, `Unipotent.lean` | `radix_translation`, `translation_unipotent` |
| `Residual.lean`, `PrefixPaths.lean` | `no_strict_of_linear_radix`, `strict_residual_split` |
| `Nilpotence.lean` | `strict_three_differences` |
| `BitPolynomial.lean` | `four_differences_zero`, `no_strict_of_cubic_moments` |
| `NoStrict.lean` | `dim3_no_strict : (∀ a, 1 ≤ I.mat a 0 0) → I.WeaklyOrients → ∀ r, ¬ I.StrictlyOrients r` for `I : MatrixInterp 3` |

## Track A status (round A-R37, 2026-12-10): above Λ

`Lanes/AstraA2/` (written by the lane `lanes/astra/A-beyond`, reviewed and imported):
`raw_ownerLeaf`, `ownerLimit_eq` (nine rows of rank Λ^ω); `raw_crown` (Λ·ω);
`ownerForest_raw_range`, `several_raw_range` (exact ranges); `rank_prefix`,
`rank_graft` (stable prefixes); `flat_three_lower`, `flat_four_lower`,
`child_four_lower`, `child_rank_iff`, `bo_lower_strict`, `raw_fourth` (lower bounds);
`Operators.B`, `strict_B`, `two_zero`, `three_lower`, `four_scale_test`;
`Flat.Site.M_rows`, `E_empty`, `E_owner_succ`; `PairMoves.pair_moves`;
`DeepCopy.rank_external`.

Not formalized: any rank for three or more pending copies under one marker, for Q′, or
for p_BO; general dimension 4 on Track C.

## Track C status (round C-R17, 2026-12-10): the bit-moment engine

`TrackC/ProofsBitMoments.lean`: `binWord`, `bitTerm`, `fitsB`, `allMasks`,
`MatrixInterp.bval`, `MatrixInterp.coef`, `BitDegree`, `MomentEdge`, `moment`,
`RoutedMomentEdge`, `markedWord`; `eval_binWord`, `value_expand`, `moment_balance`,
`no_strict_of_moments` (every dimension, every degree); `prod_entry_zero`,
`count_le_filter`, `triangular_bitDegree`.

`TrackC/ProofsBitMoments4.lean` (generated by `tracks/C-collatz/code/bit_moments_lean.py`;
about 5 minutes of kernel checking): `Moments4.no_strict_of_bitDegree4`,
`Moments4.triangular_equal_binary_diagonal`.

`Lanes/OpusC/` (Opus subagent lane `lanes/opus/C-diagonal`, reviewed and imported):
`digit_diag_eqs`, `unequal_diag_cases`; `Reach`, `CoReach`, `zeroRows`, `zeroCols`,
`equalize_dead`, `no_strict_of_dead_unequal`; `normMarkers`, `no_strict_of_dead_unequal'`;
`live_unequal_exists`, `patternA_two_free`.
`TrackC/ProofsTriangular4.lean`: `triangular_dim4_dead_unequal`.
`TrackC/ProofsGraded.lean`: `raiseCount`, `prod_level_zero`, `graded_bitDegree`,
`graded_no_strict` (any dimension, a grading with five levels ⇒ no strict rule).

## Track A status (round A-R38, 2026-12-10): the reflection side (lower half) and the dynamics of Φ

`Lanes/OpusA/` (Opus subagent lane `lanes/opus/A-reflection`, reviewed and imported):
`pull`, `reach_closure`, `epsilon_zero_le_of_reach_double`, `veblen_zero_le_of_reach_mul`,
`veblen_omega_le_of_reach_principal`, `veblen_omega_add_le_of_reach`,
`veblen_le_of_reach_shape`, `veblen_le_of_single_arc`, `gamma_zero_le_of_gadget`,
`gamma_eq_self_of_gadget_two`; two-sided: `bridge_shape_limit`, `bridge_shape_zero`,
`bridge_arc_mul`, `bridge_arc_principal`, `bridge_arc_omega_add`, `bridge_gamma0`,
`bridge_gamma_fix`, `bridge_gadget_row`; `canon_*` for `Proofs.N27.canon (· ≤ 1) true`.

`Lanes/OpusA2/` (Opus subagent lane `lanes/opus/A-dynamics`, reviewed and imported):
`arc_E`, `arcSucc_E`, `arc_M`, `rank_arcUnits` (ArcDynamics); `gadget_E`, `gadgetSucc_E`,
`gadget_M`, `gadget_pending_M`, `rank_gadgetUnits`, `gadget_pending_rank` (GadgetDynamics);
`Phi`, `fs`, `iSup_shapeOrd_fs`, `Phi_E_pos`, `Phi_square_pos`, `Phi_E_one`,
`Phi_E_one_nil` (PhiCommutes).
`Lanes/OpusC2/` (Opus subagent lane `lanes/opus/C-kindB`, reviewed and imported):
`kindB_lmark_diag`, `entry_first_mid`, `kindB_unreachable`, `kindB_first_unreachable`,
`kindB_of_t_zero`, `triangular_dim4_kindB_first`.

## Track A status (round A-R39, 2026-12-10): LU-A-C12 proved; exact ranks up to Ξ

`Lanes/AstraA3/` (Astra lane `lanes/astra/A-twomarkers`, reviewed and imported):
`flat_rank_iff`, `raw_F3`, `child_exact_iff` (Q′ = Ξ), `local_raw_range` (range below Ξ),
`raw_markerSeq`, `raw_two_U5`, `two_marker_raw_range`, `first_pair_rank`, `pair_gain`,
`bo_lower` (p_BO ≥ Ξ·ω); `Term.rank_iff`, `Value.lean`, `Capture.lean`, `Domination.lean`.
`TrackA/ReflectSucc.lean`: `omega_pow_omega_le_of_reach_succ`.
`Lanes/AstraA5/` (Astra lane `lanes/astra/A-mixed`, reviewed and imported): `raw_translated`, `raw_omega_squared`, `raw_omega_plus_one`, `raw_omega_then_a`, `raw_second`, `second_least`, base hierarchy `Levels.lean`.
`Lanes/OpusC3/` (Opus lane `lanes/opus/C-kindAC`, reviewed and imported): `gap_identity`, `kindC_dim2_dead`, `kindA_dim2_dead`, `live_unequal_is_kindB_dim2`, `restrict3_eval`, `kindAC_not_alone`, `live_unequal_alone_is_kindB`, `triangular_dim4_residual`.
`Lanes/AstraC5/` (Astra lane `lanes/astra/C-degree5`, reviewed and imported; ~10 minutes of kernel checking): `no_strict_of_bitDegree5`, `triangular_equal_binary_diagonal` (d ≤ 5). `TrackC/ProofsGraded5.lean`: `graded_no_strict6`, `triangular_dim5_dead_unequal`.

## Track A status (round A-R42, 2026-12-10)

`Lanes/OpusA3/` (reflection upper half): `isLeast_reach_succ`, `isLeast_reach_double`,
`reach_below_eps`, `reach_iff_dvd`, `eval_transfer`. `Lanes/OpusA4/` (calibration):
`P3_least_common`, `P_least_common`, `candidate_eq_iSup_Lv`, `second_lt_P3`, `chain`.
`TrackA/StackRows.lean`: `raw_stack`, `stack_one`, `stack_two`. `TrackA/BridgeExact.lean`:
`bridge_epsilon_zero_exact`, `bridge_epsilon_zero_canon`.
`Lanes/OpusC4/` (Opus lane `lanes/opus/C-isolate`): `isolate`, `no_strict_of_dead_state`, `dim4_all_live`, `dim4_kindB_one_le`, `dim4_no_strict_of_WS`, `triangular_dim4_of_someWS`, `cxEx`, `cxEx_isolate_one_fails`.
`Lanes/OpusC5/` (Opus lane `lanes/opus/C-companion`): `entry_mul`, `exit_mul`, `state1_kindC_dead`, `state1_kindA_dead`, `penult_kindA_dead`, no-edge lemmas, `dim3_*` cells, `gap_identity3`.
`Lanes/OpusA6/` (Opus lane `lanes/opus/A-bo`): `L`, `first_limit_1`…`_4`, `L_shape`, `tail_limit_*`, `X5_stable`, `X5_below`, `X5_rank_le`.
`Lanes/OpusC6/` (Opus lane `lanes/opus/C-top`): `isolate_eval_below`, `top_isolate_weak_iff`, `top_WS_iff`, `top_WS_of_through`, `dim4_no_strict_of_top_through`, `fR_through_zero`, `pxEx`.
`Lanes/OpusA5/` (Opus lane `lanes/opus/A-upper2`): `reach_multi`, `reach_veblen`, `isLeast_reach_mul`, `isLeast_reach_principal`, `bridge_mul_exact`, `bridge_principal_exact`, `reach_veblen_zero_iff`, `reach_veblen_omega_iff`.
`Lanes/OpusC7/` (Opus lane `lanes/opus/C-noedge`): digit-edge lemmas, `kindA_kindA_no_edge`, `cex`, `dim3_dead1_*`, `dim3_bigA1_*`, `dim3_bigC1_*`.
`Lanes/OpusA7/` (Opus lane `lanes/opus/A-relblock`): `L2_split`, `case_shifted`, `shifted_leaf_case`, `X5lim_split`, `S7_rank`, `leaf_moves`.
`Lanes/OpusC8/` (Opus lane `lanes/opus/C-row0`): `throughTop_pair`, `row_m_pair`, `kindB_et_ge_e1`, `kindB_et_ge_e2`, `tR_t2_row0_of_le`, `l0_row0_of_le`, `row0_iff_iso_of_not_strict`.
`Lanes/AstraC3/` (Astra lane `lanes/astra/C-dim4`; aggregate `Result.lean`): `dim4_no_strict_iff_residual`, `strict_dim4_residual`, `strict_seven_signatures`, `strict_exact_rank_two`, `no_strict_of_regular`, `translation_unipotent`. `TrackA/SigmaRows.lean`: `raw_sigma_rows`.
`TrackA/SigmaGadget.lean`: `raw_gadget2` (k two-copy markers, x bare markers, a leaf: rank veblenWith (fam k) (1+x) 0).
`TrackA/GadgetAllLevels.lean`: `cal_level`, `raw_gadget_level` (the gadget family at every level).
`Lanes/OpusA8/` (Opus lane `lanes/opus/A-upper3`): `bridge_omega_add_exact_of_reach`, `veblen_omega_two_le_of_reach_eps`, `principal_above_veblen`.
`Lanes/OpusA9/` (Opus lane `lanes/opus/A-gamma`): `reach_block_transfer`, `not_row_principal_sharp`, `Clean`, `reach_block_of_clean`, `gadget_kills_clean`, `reach_block_carry`, `gadget_b_side_of_carry`.
`Lanes/OpusC10/` (Opus lane `lanes/opus/C-digitentry`): `DigitClean`, `entry_mul_digit`, `kindC_entry_zero`, `kindA_entry_zero`, `reach2_via1`, `dim3_kindC_second_digit`, `dim3_kindA_second_digit`.
`Lanes/OpusC9/` (Opus lane `lanes/opus/C-row0b`): `tt2_dim2`, `tR_t2_row0_dim2`.
`TrackA/GadgetLimit.lean`: `gadget_level_sup`. `Lanes/OpusC11/` (Opus lane `lanes/opus/C-hpath`): `eval_snoc_01`, `eval_snoc_02`, `snoc_P`, `t01_le`, `t01_mul_zero`.
`Lanes/OpusA10/` (Opus lane `lanes/opus/A-c5`): `small_not_reach_ge`, `small_clean`, `bmap_row_iff_below_veblen_omega_two`, `small_clean_c5`.
`TrackA/GadgetLimit.lean`: `P_lt_next_stack`. `TrackA/MixedAllLevels.lean`: `raw_mixed_level` (mixed tops at every nesting level).
`Lanes/OpusC13/` (Opus lane `lanes/opus/C-residual4`): `cross_rank_le`, `strict_exact_refined`. `Lanes/OpusA11/` (Opus lane `lanes/opus/A-gamma2`): `reach_bounded_below`, `clean_veblen_omega_opow_omega`, `two_block_row_iff`.
`Lanes/OpusC15/` (Opus lane `lanes/opus/C-hpath2`): `hpath_core`, `hpath_norm`, `dim3_kindC_second`, `dim3_kindA_second`, `dim3_cell_*`.
`Lanes/OpusC14/` (Opus lane `lanes/opus/C-l0cert`): `l0_dim2_le`, `l0_row0_dim2`, `l0_row0_of_tt2`.
