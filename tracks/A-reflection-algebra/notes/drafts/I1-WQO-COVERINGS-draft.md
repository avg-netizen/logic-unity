# Coverings of Qi's basic Laver patterns, WQO, and rank (I1 component 5) — draft

2026-12-14. Lane: component 5 / front 2 of `I1-PROGRAMME.md`. The setting is Candidate A
syntax: Qi's rows and steps. Sources: Lean
`lean/LogicUnity/CrossRepo/PatternCoverings.lean`; scripts
`tracks/A-reflection-algebra/code/i1_wqo_coverings.py` and `i1_wqo_forest_checks.py`.
Grades: **PROVED** = checked by the Lean kernel (`lake env lean`, no `sorry`, no `native_decide`,
axioms only `propext, Classical.choice, Quot.sound`); **EXECUTED** = exhaustive bounded
computation; **PAPER** = an argument given here but not formalized; **CONJECTURE**.

Separation from `I1-FIRST-WAVE-COVERINGS-WQO.md` (9808a0c). That note gives a block covering
on the word codes of first-wave fragments of the *reflection diagram*. This note covers
*Qi's pattern syntax* and how coverings relate to *Qi's rank* (`HasRankRaw`). There is no
fragment on which the two relations were compared. Their objects are induced reflection
diagrams, ours are literal row lists.

## 1. Definitions

A pattern `p` of length `n` has the names `0 … n+1`, standing for Qi's θ₀ < … < θ_{n+1}.
Row `(s, l)` stands for an embedding `j` with crit θ_{s[0]} and arrows `s[k] ↦ s[k+l]`. This is
clause 2 of Qi's definition of a basic Laver system.

- **Realization covering** `P ⊑ Q` (Lean `Covers`): a strictly increasing map `f` on names
  that fixes `0, 1, 2`, such that each row of `P` has a row of `Q` with critical name
  `f(crit)` that contains every arrow `f(x) ↦ f(y)`. It is reflexive and transitive
  (`covers_refl`, `covers_trans`, PROVED).
  **This is the analogue of Wilken's coverings.** Wilken (2021, Def. 4.1, after Carlson) defines
  a covering as a `≤₀`-increasing injection that maintains the `≤ᵢ` relations forward only.
  The matching property is realization transfer (PAPER, one line): if `(θ, j)` realizes `Q`,
  then `(θ∘f, j∘g)` realizes `P`, where `g` picks the matched rows. The base `0,1,2` carries
  Qi's m-lined condition. Wilken's "a cover of a cover is a cover" is the same composition
  argument.
- **Realization embedding** (`embed` in the script): a covering where the matched row,
  restricted to `f[names P]`, is exactly the image of the row. This is Carlson's
  "embedding" (iff), so it is stronger than covering.
- **Prefix**: `P = Q.del^k`. It is a special case of covering, with `f = id`.
- On **forest patterns** `pat x` (`RawBLP.lean`) there are two forest-level relations. They
  are read off Qi's pointer-sequence syntax, because Qi's `ps(g)` is a Carlson order-1
  pattern (A-R03):
  - `Emb` (Lean): the ordered homeomorphic (Kruskal-type) embedding of the ordered forests.
    It is an increasing injection of nodes in depth-first order that preserves *and*
    reflects ancestry. It is defined inductively by `nil` / `split` / `root`.
  - `fcover` (script): Carlson's order-1 covering. It is an increasing injection that
    preserves ancestry *forward only*.

## 2. Results

**R1. On forest patterns, a realization covering is just a prefix.**

| | |
|---|---|
| Grade | EXECUTED for all forests with ≤ 6 nodes. PAPER for all forests. |
| Statement | `pat x ⊑ pat y ⟺ pat x` is a prefix of `pat y`. |
| Why (PAPER) | Every name ≥ 3 is the top of a row. Row 2 pins `f(3) = 3`. A node row `i` has arrows `1 ↦ i, 2 ↦ i+1`, and every forest row with the same critical name sends `1, 2` to consecutive names. So `f(i+1) = f(i)+1`, and `f` is the identity. |

**R2. Realization covering is not a WQO on valid patterns.**

| | |
|---|---|
| Grade | PROVED. |
| Family | `A n` = `n+1` bare roots, then one child of the last root. As a pointer sequence: `(0,…,0,n+1)`. |
| Lean | `covers_antichain : ∀ n m, n ≠ m → ¬ Covers (A n) (A m)` |
| | `valid_A : Valid (A n)` (Qi's well-formedness, `RawBLPWellFormed.Valid`) |
| | `rank_A : HasRankRaw (A n) ω` |

So there is an infinite antichain of valid patterns, all of the same rank ω. It is also an
antichain for the realization embedding and for prefix, because both are stronger than
covering. Proof shape: row 2 forces `f 3 = 3`; the root rows force `f(t+4) = f(t+3)+1`; the
child row then forces `f(n+3) = m+3`.

**R3. Qi's rank is not monotone under realization covering.**

| | |
|---|---|
| Grade | PROVED. |
| Lean | `covers_not_rank_monotone` |
| `P₁` | `(0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2` — one root, rank 1 |
| `Q₁` | `(0,1,2)/1 (0,1,2,3)/1 (0,3,4)/1 (0,1,2,3,4,5)/2` — rank 0 |
| Facts | Both are `Valid`, `Covers P₁ Q₁` holds with `f = id`, and both ranks are exact. |

The derivation of rank 0 is `Q₁ –M→ (…,(2,3,4,5)/1) –M→ (…,(0,4,5)/1) –del→ –del→ base`. Each
step is checked by `decide` on a closed term.

There is a same-length version with a large gap, `covers_rank_gap` (PROVED):

| `P₂` | `(0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,3,4,5)/2` — rank ω^ω |
|---|---|
| Relation | valid `P₂` covers into valid `Q₁` by the identity on names |
| Length | both have four rows |
| Why rank ω^ω | after four `M` steps `P₂` becomes the forest pattern of a 3-node chain (`raw_theorem_O`) | The mechanism: the last row `(0,1,2,3,4,5)/2`
contains every arrow of `P₁`'s root row, but its case is `M`, not successor.

**R4. More violations of monotonicity, and prefix monotonicity.**

| | |
|---|---|
| Grade | EXECUTED. |
| Scope | All valid patterns with ≤ 2 rows above the base. |
| Ranks | 100 of 120 ranked. 20 did not finish within a budget of 4000 steps. None of the 100 needed an inferred limit. |
| Covering pairs | 244 among ranked patterns. 53 are not prefixes. 228 are also realization embeddings. |
| Violations | 8, all exact: rank P > rank Q, with Q of rank 0 each time. P has rank 1 (as in R3) or ω^ω. The targets put a row `(0,3,4)/1`, `(1,3,4)/1`, `(0,2,3,4)/1` or `(1,2,3,4)/1` before a transient `(0,1,2,3,4,5)/2`. |
| Prefix | No failure: rank(p.del) ≤ rank(p) on every ranked pattern in range. |
| Junk-row family | Take any forest pattern `P`, ending in row `(s,l)` at index `n`. Build `Q = P.del + J + (s ++ [n+2])/l`, with `J` any valid row at index `n`. Then `P ⊑ Q` by `f = id`. On all forests with ≤ 3 nodes: 219 valid `Q`, 154 with exact rank, 125 of those with rank Q < rank P, and every one of the 8 `P` has such a `Q`. In every listed case the minimum is reached at `J = (0,n,n+1)/1` with rank Q = rank(P.del): ω^ω ↦ ω, ω² ↦ ω, ω+1 ↦ ω, ω ↦ 1. This equality is observed in 8 cases, not proved. (`i1_wqo_coverings.py junk 3 2000`; the run with ≤ 4 nodes and budget 20000 hit the 10-minute cap.) |

**R5. On forest patterns, Kruskal-type embedding is rank-monotone.**

| | |
|---|---|
| Grade | PROVED. |
| Lean | `o_le_of_emb : Emb x y → x.o ≤ y.o` |
| | `rank_mono_emb : Emb x y → HasRankRaw (pat x) α → HasRankRaw (pat y) β → α ≤ β` |
| Proof | It goes through `raw_rank_forest` (Theorem O from the literal row operations). The only ordinal facts used are monotonicity of `+` and of `ω^·`, plus `a ≤ ω^a`. |
| `Emb` = script's `kruskal` mode | EXECUTED: identical on all pairs of forests with ≤ 7 nodes (297,666 pairs, 0 disagreements). |

**R6. Carlson's order-1 covering is rank-monotone on forest patterns.**

| | |
|---|---|
| Grade | EXECUTED. |
| Scope | All pairs of depth-first forests with ≤ 7 nodes: 60,344 `fcover` pairs, 0 violations of `o(x) ≤ o(y)`. |
| Factorization | `fcover` = (add ancestry on the same listing) ∘ `Emb` onto the induced image. |
| First factor | EXECUTED: 19,354 ancestry-extension pairs, 0 violations. |
| Second factor | Is R5. |
| A Lean proof of the first factor | CONJECTURE (not attempted). |

**R7. Carlson's order-1 covering is a WQO.**

| | |
|---|---|
| Grade | PAPER, standard. It is Carlson 2016, Thm 3.1, one order down. |
| Argument | If the heights in a sequence are unbounded, map `P₀` into a long enough chain of some `P_j`. Forward preservation is automatic in a chain. If heights are bounded by `h`, use Higman's lemma iterated `h` times for ordered forests of height ≤ h. |
| `Emb` | Also a WQO: Kruskal's theorem in its ordered (planar) form. Mathlib does not have it, so it is not formalized. |

## 3. What this says for component 5

1. **Blocked for literal Candidate A syntax.** This applies to the natural realization
   covering (Wilken's notion transported to rows and arrows). On valid patterns it is not a
   WQO (R2) and Qi's rank is not monotone under it (R3, R4). Both failures come from the same
   structural fact. In a basic Laver pattern every name except `0,1,2` is the top of a row
   (the staircase), so a covering has almost no room. Carlson's and Wilken's patterns are
   arbitrary finite subsets of ordinals, and coverings may skip points freely.

   The rank failure is of a different kind. A pattern's rank is computed by Qi's process on
   its *last* row. A covering may land a row inside a longer transient row, whose `M`-step
   discards it. So for Candidate A, "rank = size of the least realization" is false at the
   syntax level. Wilken gets monotonicity for free from pointwise minimality of isominimal
   realizations; that argument does not transfer.

   Corollary for the programme: a Kruskal-type independence statement cannot be phrased as
   "valid BLPs are WQO under covering", and rank cannot serve as the reification measure of
   that relation.

2. **Plausible on the forest fragment, at strength ε₀.** On forest patterns `pat x`, Carlson's
   order-1 covering (via Qi's own dictionary `ps(g)` ↔ order-1 patterns) does three things:
   - it is a WQO (R7);
   - it is monotone for Qi's rank (R6 EXECUTED; the Kruskal sub-relation is PROVED, R5);
   - its ranks exhaust ε₀ (Theorem O).

   **CONJECTURE:** over RCA₀, "forest patterns are WQO under order-1 coverings" is equivalent
   to WO(ε₀), so it is unprovable in ACA₀ / PA. This is the order-1 shadow of Wilken's result
   for order 2 (unprovable in KPℓ₀ ≃ Π¹₁-CA₀, ordinal 1^∞).
   - Heuristic, upper half: the bounded-height parts have maximal order types along the
     ω-tower.
   - Heuristic, lower half: a reification by `o` works once R6 is proved, because a bad
     sequence must avoid `o`-increase.

   Note that WQO of `Emb` is a form of Kruskal's theorem; for Kruskal's theorem the known strength is the small Veblen ordinal, far above ε₀. Its strength
   does **not** match the rank ordinal, so `fcover`, not `Emb`, is the calibrated relation.

3. **What would unblock the general case (open).** Two options, both stated only as
   questions. Neither is a new formalism; both are relations on Qi's syntax.
   - A covering into *realizations* rather than into patterns. Names of `P` would go to
     ordinals generated in a realization of `Q`, not to names of `Q`. This restores the
     freedom to skip points.
   - A covering restricted to patterns that are already normalized, so that every last row
     is of successor or limit type. That would remove the R3 mechanism. Whether ranks of
     normalized patterns are monotone under covering was not tested.

   Rank comparison on strips and reflection certificates belong to the other agent and are
   not touched here.

No novelty or priority is claimed. The WQO facts in R7 are standard: Higman, Kruskal,
Carlson 2016.
