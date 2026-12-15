# Upper witness (U₁): the Σ₂ half is solved; two row-one reach facts remain (pure R₂, II-3) — draft

2026-12-15 · claudep lane (upper witness) · continues A-R1082 (`RnSigmaOmegaOmega`), A-R1032
(`RnFirstPairWitness`). Lean: `lean/LogicUnity/CrossRepo/RnUpperWitness{Base,Sigma,}.lean`
(153 + 509 + 139 lines, all new; no existing file edited).

Grades: **PROVED** = Lean theorem, checked with `lake env lean` and
`lake build LogicUnity.CrossRepo.RnUpperWitness` (3694 jobs, no errors); no `sorry`, no
`native_decide`, every `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
**EXECUTED** = a computation was run. **CONJECTURE** = not established.
The only standing hypothesis is `hR : presents (· ≤ 2) false rows`.

## Outcome

(U₁) is **not** proved unconditionally. Halting case 2: the blocking lemmas are stated
exactly, and everything before them is proved.

- **The Σ₂ back-and-forth is solved in general (PROVED).** `pair_of_roots`: if `E` is a limit,
  `E·ω < ε_(ω^m)` (m ≥ 1), and the block roots of `E` reach across their blocks in row one
  (`Roots rows E`), then `E·ω <₂ E·ω + E`. The proof makes **no assumption about row two**.
- **(U_n) for every n ≥ 1 reduces to two row-one facts (PROVED, uniform in n).**
  `upper_of_steps`: with `E = ε_(ω^n)`,
  - (B1_n) `E·k ≤₁ E·(k+1)` for every finite `k ≥ 1`, and
  - (B2_n) `E·ω ≤₁ E·(ω+1) + n`

  imply the whole of (U_n): `E·ω <₂ E·(ω+1)`, `E·ω ≤₁ E·(ω+1)+n` and `E ≤₁ E·(ω+1)+n`.
  `sigma_eq_of_steps`: (B1_n) and (B2_n) for all n ≥ 1 imply **σ = ε_(ω^ω)**.
- **Cross-check (PROVED).** The same law with `E = ε₀`, `m = 1` re-proves the first pair:
  `firstPair_via_roots : rows 2 (ε₀·ω) (ε₀·ω + ε₀)`. Its inputs (`roots_epsilon_zero`) are
  the pure-R₁ block laws `reach_mul`/`reach_omega`, transported by `agree_P`. EXECUTED: a
  dependency walk over the kernel terms shows that `firstPair_via_roots` uses neither
  `firstPair_witness_of_presents` nor `pure_sigma2`. (It does reach
  `second_diagonal_of_pairTargets`, but only through `agree_P`, i.e. to identify *row one*
  with pure R₁. The back-and-forth itself never consults row two.)

## The idea: row-two atoms next to a far-reaching root are all false

The first-pair proof needed row two to be diagonal so that the Σ₂ check reduced to pure R₁.
Below `ε_ω·(ω+1)`, row two is far from diagonal (nests of every depth, A-R1073/1076). The way
around this: the back-and-forth moves only blocks that sit on a **root**, i.e. a point `L`
that reaches `m` steps past every point it moves. Every row-two atom such a move can create
or destroy has the form `u <₂ y`, where `u ≤₁ L` reaches `y + m`. The level bound of A-R1082
(`epsilon_omega_pow_le_source`) makes every such atom false below `ε_(ω^m)`. So the moves
see only row-one atoms, and those are constant by transitivity and the interval property.

General laws (`RnUpperWitnessBase`, all PROVED):

| name | statement |
|---|---|
| `not_rows2_of_reach_m` | `u < ε_(ω^m)`, `u < y`, `u ≤₁ y+m` ⇒ `¬ u <₂ y` |
| `root_atoms` | `L < ε_(ω^m)`, `L ≤₁ L+o+m`, `u < L` ⇒ (`u ≤₁ L+o ↔ u ≤₁ L`) and `¬ u <₂ L+o` |
| `constAbove_of_reach` | such a root is a constant-atom wall (`RnSharedExact.ConstAbove`) |
| **`blockIso`** | roots `X, Y < ε_(ω^m)` reaching `X+B+m`, `Y+B+m` ⇒ `[X, X+B] ≅ [Y, Y+B]` (rows 1, 2) |
| `blockIso_lt`, `reach_closed_block` | the same for all offsets below a limit `E`; closure of block reach |

`blockIso` replaces the old `pure_locality` and `block_transfer` (pure R₁ only) with a
statement about the full R₂ language. It is `RnSharedExact.iso_of_zeroC`, with the
constant-atom and zero-atom hypotheses discharged by the level bound.

## The back-and-forth (`RnUpperWitnessSigma`, all PROVED)

Notation: `a = E·ω`, `b = a + E`, and blocks `[E·k, E·(k+1))`. `Roots rows E` means
`E·k ≤₁ E·k + c` for `k ≥ 1`, and `a ≤₁ a + c`, for all `c < E`. Derived from it:
`Roots.chain` and `Roots.reach` (every block root reaches every point below `a`), and
`Roots.reach_omega` (`E·k ≤₁ a`). `Roots.cross` gives the crossing atoms: for `u < E·M`,
`u ≤₁ a+o ↔ u ≤₁ E·M+o`, and both row-two atoms are false. `Roots.iso` gives
`[a, a+E) ≅ [E·M, E·M+E)`.

- **Forward** (`sigma2_fwd`): universal witnesses in the top block `[a, b)` are moved to a block
  `[E·M, E·M+E)` above all lower points. `tail_sameType` is a general lemma: a tail map keeps
  the complete atomic type, given the block iso and equal crossing atoms.
- **Backward** (`sigma2_bwd`): an existential block in `[a, b)` is copied to `[E·M, E·M+E)`.
  Given arbitrary universal witnesses below `a`, every point above `d = E·(M+1)` is first
  **reflected** below `d` through `d ≤₁ …`. `reflect_type` is a one-block Σ₁ reflection of a
  complete atomic diagram (`diag` plus equations), which fixes the points already below `d`.
  Then `[E·M, d)` is moved up to the top block. This replaces the old finite-reflection map
  `ρ` of `R1 ε₀ γ`.
- Prefix lengths 0 and 1 come from `a ≤₁ b` (`Roots.top_end`).

## What blocks (U₁): exactly two row-one facts about ε_ω

- **(B1₁)** `ε_ω·k ≤₁ ε_ω·(k+1)` for every finite `k ≥ 1`. CONJECTURE. Wilken support (my
  reading, one route): Thm 4.2a, case `m_n > 1`, `α_{n,m_n} = k+1`, `χ = 0`, gives
  `pred₁(ε_ω·(k+1)) = o((ε_ω, k)) = ε_ω·k`. Second route: the ε₀ analogue is PROVED here
  (`roots_epsilon_zero`).
- **(B2₁)** `ε_ω·ω ≤₁ ε_ω·(ω+1)+1`. CONJECTURE. This is a digest "safe" value with two
  routes: `pred₁(ε_ω·(ω+1)+1) = ε_ω·ω` (Thm 4.2a plus the p. 61 example), and
  `lh(ε_ω) = ε_ω·(ω+1)+1`.

Both are pure reach (Σ₁) statements. No Σ₂ verification remains anywhere in (U_n).

Why they are not proved here (analysis, not attempted in Lean). Any proof of (B1₁) must
reflect configurations in `[ε_ω·k, ε_ω·(k+1))` downward. Every route I checked needs the
row-one structure of the finite-index epsilons ε_N. Three facts would be needed:
- ε_N is an open wall;
- `ε_N ≤₁ ε_N·2`, an ε_N-universality analogous to `epsilon_reaches`;
- a translation law inside blocks.

The only existing positive reach theory, `epsilon_reaches` (forest extraction), covers ε₀
alone. (B2₁) is harder still. It is the ζ_{ε_ω} = 1 phenomenon, and reflecting the pair
`(a, b)` below `a` needs pairs `ε_N·ω <₂ ε_N·(ω+1)` shifted into blocks, for unboundedly many N.
By `pair_of_roots` (m = 1), those pairs would in turn follow from `Roots rows ε_N`.
Suggested next target: `Roots rows ε₁`. It would give `ε₁·ω <₂ ε₁·(ω+1)` through
`pair_of_roots` with m = 1, as the first new pair, and it isolates the ε_N-universality
problem at its smallest case.

## Files

- `RnUpperWitnessBase.lean`: exclusion corollaries, constant atoms, `blockIso`.
- `RnUpperWitnessSigma.lean`: `reflect_type`, `tail_sameType`, `Roots`, `sigma2_fwd/bwd`,
  `pair_of_roots`.
- `RnUpperWitness.lean`: `roots_epsilon_zero`, `firstPair_via_roots`, `upper_of_roots`,
  `roots_of_steps`, `upper_of_steps`, `sigma_eq_of_roots`, `sigma_eq_of_steps`.

Namespace `LogicUnity.CrossRepo.RnUpperWitness`. The modules are not yet imported by
`LogicUnity.lean` or by an audit gate, because this lane edits no existing file.
