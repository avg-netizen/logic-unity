# `Roots rows ε₁`: ε₁ is an open wall, its block roots reach, the top block needs one atom family (pure R₂, II-3), draft

2026-12-15 · Claude lane (`Roots rows ε₁`) · continues A-R1087 (`RnUpperWitness*`), A-R1082
(`RnSigmaOmegaOmega`). Lean: `lean/LogicUnity/CrossRepo/RnRootsEps{Base,Blocks,}.lean`
(433 + 155 + ~560 lines, all new; no existing file edited).

Grades: **PROVED** means a Lean theorem, checked with `lake env lean` and
`lake build LogicUnity.CrossRepo.RnRootsEps` (3697 jobs, no errors). There is no `sorry` and no
`native_decide`, and every `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
**CONJECTURE** means not established. The only standing hypothesis is
`hR : presents (· ≤ 2) false rows`.

## Outcome (halting case 2, with the blocker isolated exactly)

- **ε₁ is an open wall** (`≤₁`-minimal). More generally, every additively principal `X` with
  `P = ε₀·(ω+1) < X ≤ ε₁` is an open wall. PROVED (`openWall_of_principal`,
  `eps_one_openWall`).
- **ε₁ reaches ε₁·2.** `ε₁ ≤₁ ε₁ + c` for every `c < ε₁`, with `[ε₁, ε₁+c] ≅ [F c, F c + c]`.
  PROVED (`eps_one_iso`, `eps_one_reach`, `eps_one_reach_two`).
- **Every block root reaches across its block.** For every finite `k ≥ 1`, `ε₁ ≤₁ ε₁·k`
  and `ε₁·k ≤₁ ε₁·k + c` for all `c < ε₁`. Also `ε₁ ≤₁ ε₁·ω`. PROVED (`eps_one_blocks`,
  `eps_one_reach_omega`). This is the `blk` field of `Roots rows ε₁`.
- **`Roots rows ε₁ ↔ LimitAtoms rows`** and **`LimitAtoms → ε₁·ω <₂ ε₁·ω + ε₁`**. PROVED
  (`roots_eps_one_iff`, `roots_eps_one_of`, `pair_eps_one_of`). The `top` field is the only
  open part, and it is equivalent to:

  > **LimitAtoms (CONJECTURE; Wilken: `Succ₂(ε₁·ω) = {ε₁·ω, ε₁·(ω+1)}`).** For every limit `λ`
  > with `0 < λ < ε₁` and `ε₁·ω ≤₁ ε₁·ω + λ`, the atom `ε₁·ω <₂ ε₁·ω + λ` is false.

  (`limitAtoms_iff_top`: LimitAtoms ⟺ `∀ c < ε₁, ε₁·ω ≤₁ ε₁·ω + c`.)

## The general laws (all PROVED)

| name | statement |
|---|---|
| `cov_mono`, `pr_shift`, `cov_shift` | term coverings (`RnDepthTwo.Cov`, `Pr`) are monotone and move along `IsoBelow` |
| `exists_wall` | below an open wall that is a limit, hard walls are cofinal |
| **`reach_step`** | `X` additively principal open wall, `δ < X` an open-wall non-successor reaching `δ + D` (`D < X`) ⇒ `[X, X+D] ≅ [δ, δ+D]` and `X ≤₁ X + D + 1` |
| **`tower_le_of_reach`** | `u < X ≤₁`-reaches additively principal `X > P` (`u < ε_ω`) ⇒ every term covered in `(1, y₀]`, `y₀ < X`, has all `ω`-exponential iterates `≤ u` |
| **`translate`** | inside the reach of an additively principal open wall `X > P`, `X + x ≤ₖ X + x' ↔ x ≤ₖ x'` for `P+1 ≤ x ≤ x'` (the top point `X + x'` need not be reached) |
| **`rows1_of_copies`** | `X ≤₁ X + c` from cofinal copies `Z` (`[Z, Z+c) ≅ [X, X+c)`, low points see both alike); generalizes `rows1_of_limit_walls` to sources that are not open walls |
| `not_rows2_of_reach_param` | `s` reaching `[s, y)` with no `≤₁`-predecessor in `(p, s)` is no row-two source of `y > s+1` (a `Σ₂` sentence with parameter `p`) |

### Why every additively principal `X ∈ (P, ε₁]` is ≤₁-minimal (`tower_le_of_reach`)

Let `ρ` be the least `u < X` with `u ≤₁ X`. Then `ρ` is an open wall and `ρ > 1`, and
`[ρ, ρ+P] ≅ [ε₀, P]` holds (`iso_of_zero`; the row-two zero atoms are false by the level bound
of A-R1082). The relative shift `RnSharedExact.relative_shift` gives
`[ρ+P+1, ρ+P+1+B] ≅ [1, 1+B]` for every `B < X`. So every covering in `(1, y]` (`y < X`) is
copied above `ρ`, inside the reach of `ρ`. Two consequences follow:

- `ρ` can `≤₁`-wrap the copy, so the set of covered term values is closed under `v ↦ ω^v`.
- The rank lemma `RnDepthTwo.rank` makes `ρ` divisible by `ω^(val t)` for every covered `t`.

The seed is `nest 0 (wrap nil nil)`, "the first pair `(ε₀·ω, P)`, then a point", of value
`ε₀ + 1`. Its iterates have supremum `nfp (ω^·) (ε₀+1) = ε₁` (Mathlib `epsilon_succ_eq_nfp`).
Hence `ρ ≥ ε₁`, a contradiction for `X ≤ ε₁`.

### Why ε₁ reaches ε₁·2 (`reach_tower`, `eps_one_iso`)

Let `F η = ω^(ε₀+2+η)` (additively principal, `> P`, hence an open wall). Induction on `η`
with `reach_step` (δ = `F η'`, `η' < η`) and closure at limits gives `F η ≤₁ F η + η`. Then
`reach_step` at `X = ε₁` with `δ = F c` gives `ε₁ ≤₁ ε₁ + c + 1` for every `c < ε₁`.

### Blocks (`eps_one_blocks`)

`ε₁·(k+1) + c = ε₁ + (ε₁·k + c)`. Inner induction on `c` supplies the reach of `ε₁` below that
point. `translate` then reduces `ε₁·(k+1) ≤₁ ε₁·(k+1)+c` to `ε₁·k ≤₁ ε₁·k+c`. No compression or
row-two input is needed.

### Top block, conditional (`eps_one_top`)

`rows1_of_copies` at `X = ε₁·ω`, with copies `Z = ε₁·K` (block roots above the parameters),
needs the following.

- `IsoBelow (ε₁·K) (ε₁·ω) c` (`iso_of_zeroC`), which uses three facts:
  - The low points that reach past a block end are exactly the block roots (`reacher_eq`,
    from `inside_block`: `ε₁·j + b ≰₁ ε₁·(j+1)` for `0 < b < ε₁`).
  - Block roots `ε₁·j` are no row-two sources of points they reach (`rootSource`, via
    `not_rows2_of_reach_param` with `p = ε₁·(j−1)`).
  - The zero atoms `ε₁·ω <₂ ε₁·ω + c'` are false for `0 < c' < c`.
- For the last item, the level bound covers `c'` when `c' + 1 < c`, and
  `RnAnFamily.not_rows2_succ_target` covers successor `c'`. The one remaining case is
  `c = λ + 1` with `λ` a limit. That case is **LimitAtoms**.

## Why LimitAtoms is a real blocker (analysis, not a proof)

- Every reflection proof of `ε₁·ω ≤₁ ε₁·ω + λ + 1` must place a copy of the witness `ε₁·ω + λ`.
  Its atom with the parameter `ε₁·ω`, `rows 2 (ε₁·ω) (ε₁·ω + λ)`, is exactly the unknown.
  Conversely, LimitAtoms follows from top by the level bound, so the two are equivalent
  (PROVED).
- Unlike `ε₁·j` (finite `j`), the source `ε₁·ω` has cofinally many `≤₁`-predecessors. So the
  parameter `Σ₂` sentence of `rootSource` does not apply.
- For `λ = ω` one sentence works: "some `x > p` reaches everything above it, and nothing
  strictly above `x` reaches anything". In general, the interval `[ε₁·ω, ε₁·ω + λ)` is a copy
  of `[F, F+λ)` and can contain far-reaching roots. A refuting `Σ₂` sentence then has to depend
  on the structure of `λ`. That points to an induction over `λ`, i.e. a piece of Wilken's `≤₂`
  calculus (Cor. 4.6, Subcase 2.2, for `ε₁·ω`).
- Easy partial case, not formalized: `λ ≤ P` follows from
  `not_rows2_of_pairs_cofinal`, since there is no pair strictly inside.

## Uniformity (CONJECTURE, outline)

Every step is uniform in `N` once a `Pr N` pair (a depth-`N` nest) exists below `ε_(N+1)`:

- the seed `nest N (wrap nil nil)` has value `ε_N + 1`, and its iterates have supremum
  `ε_(N+1)`;
- `F η = ω^(ε_N+2+η)`;
- `translate` and `inside_block` are written for `ε₁`, but their proofs use only "additively
  principal open wall `> P`".

The `Pr 1` pair below `ε₂` would come from `ε₁·ω <₂ ε₁·ω + ε₁`, i.e. from LimitAtoms at `ε₁`.
So `Roots rows ε_N` for all finite `N` reduces to LimitAtoms at each `ε_N`. This chain is not
formalized: the files are specialized to `ε₁`. (B1₁) (`ε_ω·k ≤₁ ε_ω·(k+1)`) was not attempted.
Its first input, `ε_ω` being an open wall, would need towers cofinal in `ε_ω`, i.e. nests of
every depth.

## Files

- `RnRootsEpsBase.lean`: covering transport, `exists_wall`, `reach_step`,
  `tower_le_of_reach`, `openWall_of_principal`, `F`, `reach_tower`, `eps_one_openWall`,
  `eps_one_iso`, `eps_one_reach`, `eps_one_reach_two`.
- `RnRootsEpsBlocks.lean`: `walls_of_openWall`, `isoE_of_principal`, `translate`,
  `eps_one_blocks`, `eps_one_reach_omega`.
- `RnRootsEps.lean`: `rows1_of_copies`, `not_rows2_of_reach_param`, `inside_block`,
  `reacher_eq`, `rootSource`, `constAbove_root`, `LimitAtoms`, `eps_one_top`,
  `roots_eps_one_of`, `pair_eps_one_of`, `limitAtoms_iff_top`, `roots_eps_one_iff`.

Namespace `LogicUnity.CrossRepo.RnRootsEps`. These modules are not imported by
`LogicUnity.lean` (this lane edits no existing file).
