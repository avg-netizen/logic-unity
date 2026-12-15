# F2 — does closure under application change rank?

2026-12-15 · claudep lane F2 · Lean file `lean/LogicUnity/CrossRepo/AppRank.lean` (new; no existing file edited).

## Verdict

**The self-applicative extension, as it exists in `LaverFBridge`, cannot see application through rank.**
In the Laver tables the application clause of the lifted order `Prec` is contradictory on leveled
terms, so the order is "smaller critical level" and its rank is exactly the index of the term's
critical point, always finite. On p₁ and its successors the comparison with Candidate A therefore
turns only on *where the label is put*:

- label at the row's critical point: all of p₀, p₁, p₂, p₃ get one rank (disagreement by collapse, first at p₁);
- label at Qi's last cardinal: the two orders agree, for every labelling.

Neither outcome is the sharp negative theorem for Candidate A, and neither is an ordinal invariant
that sees a moving embedding. The rank of the extension is the realization-size measure itself
(a count of critical points), and the test at p₁ cannot separate the two hypotheses because every
step in the chain is a successor step. The question is decided at the first limit pattern, with a
repaired lift of Qi's order (next step, below).

## 1. Precise statement

**Objects taken from `LaverFBridge`.** A `LevelSystem S` (terms `S.T`, application `S.dot`, values
`S.val n t` in the level-`n` table), Qi's lifted order `S.Prec`, and `wf_on_leveled`: `Prec` is
well-founded on `Leveled S := {t // ∃ n, S.val n t ≠ 0}`.

**Rank in the extension (no choice needed).**
`rk x : Ordinal := IsWellFounded.rank (PrecL S) x` for `x : Leveled S`, where `PrecL` is `Prec`
restricted to leveled terms. Auxiliary: `lev x := Nat.find x.2`, the first nonzero level
(in the tables, `k + 1` where γ_k is the critical point of the term).

**Rank order in Candidate A (no choice needed).**
`RankLtA q p := ∃ α β, HasRankRaw q α ∧ HasRankRaw p β ∧ α < β`.

**"Rows of p₁ and its two successors."** `succPat n := base ++ [(0,1,2,k+3,k+4)/2 : k < n]`.
`succPat 1` is the p₁ of `LaverFBridge` §3; `succPat 2`, `succPat 3` are read as its first two
successors (`succPat_literal`, by `decide`). Row `j+2` of p₃ is the last row of the prefix
`succPat j` (`succPat_prefixes`, by `decide`), so "the order on rows" is the order on the patterns
p₀ … p₃. The first base row is not a pattern with a rank and is left out.

**Design choice 1 (forced): labelling instead of realization.** A `LevelSystem` has no action on
cardinals, so the row laws of a pattern cannot be stated in it and "the term realizing a row" is
not definable from existing objects. What can be stated is where a label sits:

    structure Labelling S (fam : ι → Pat) (name : Pat → ℕ) where
      θ : ℕ → ℕ,  θ_mono : StrictMono θ,  lab : ι → Leveled S,
      crit : ∀ i, lev (lab i) = θ (name (fam i))

Each cardinal name gets a level, strictly increasing as in every realization
(`p1_theta_strictMono`), and each pattern gets a leveled term at the level of the name `name`
picks. The theorems are universal over labellings, so they hold for anything that satisfies more.

**Design choice 2 (two readings of "its label").**
- **A, `critName`** — the first entry of the last row: the label is the embedding that realizes the
  row. This is what a `P1Realization` supplies; its three rows share one critical point
  (`p1_rows_same_crit`).
- **B, `topName`** — the last entry of the last row: the label sits at Qi's last cardinal, which is
  what the docstring of `Prec` and §3.2 item 4 of the draft say the first clause compares.

**"Agrees with"** means: for all `i, k`, `S.Prec (lab i) (lab k) ↔ RankLtA (succPat i) (succPat k)`,
and the same with `rk (lab i) < rk (lab k)` on the left.

## 2. Results

All **Lean**, in `AppRank.lean`, unless marked.

General (`Projective S`: level `n` is level `n+1` mod `2^n`; not an axiom of `LevelSystem`, proved
for the tables as `laver_projective`):

| name | statement |
|---|---|
| `clause_two_dead` | no two leveled terms satisfy "same nonzero levels and `x = y·c`" |
| `prec_iff_lev` | `S.Prec x y ↔ lev x < lev y` |
| `rank_blind_to_application` | the above, `rk x < rk y ↔ lev x < lev y`, `rk x = rk y ↔ lev x = lev y`, and `rk x < ω` |
| `no_omega_chain_below` | no leveled term has an increasing ω-chain below it |
| `crit_app_ne` | in every `EmbeddingAlgebra`, `crit (y·c) ≠ crit y` (same fact, not a table artefact) |

Laver tables:

| name | statement |
|---|---|
| `lev_pwL` | every level `m+1` is inhabited (term of value `2^m`) |
| `laver_rk` | `rk x = lev x − 1`: the rank is the index of the critical point |

The chain:

| name | statement |
|---|---|
| `rank_succPat` | `HasRankRaw (succPat n) n` for every `n` |
| `rankLtA_succPat` | `RankLtA (succPat i) (succPat k) ↔ i < k` |
| `Labelling.prec_iff` | `Prec (lab i) (lab k) ↔ name (fam i) < name (fam k)`, any family, any `name` |
| `Labelling.order_independent` | two labellings in any two projective systems induce the same order |
| `top_agrees`, `top_rk_agrees` | **reading B: agreement**, all `i, k` (p₁ and two successors are `i, k ≤ 3`) |
| `crit_collapses` | **reading A: collapse**, `rk (lab i) = rk (lab k)` and no `Prec`, all `i, k` |
| `crit_disagrees_at_p1` | reading A: `RankLtA p₀ p₁` but equal `rk`; the first disagreement |
| `laverCritLabelling`, `laverTopLabelling` | both kinds of labelling exist in the tables |
| `top_rk_value` | reading B in the tables: `rk (lab n) = θ(n+3) − 1`, against Qi's rank `n` |

**What this says.**
1. The order in the extension is a function of the pattern's names only
   (`Labelling.prec_iff`): it is the same for every level system, every choice of terms, and does
   not mention `dot`. In that precise sense rank *order* is blind to application.
2. The rank *value* is not Qi's rank. It is the level, i.e. the number of critical points below
   the label. For a genuine applicative realization that number is where the growth sits
   (`P1Realization.span`: θ₄ ≥ θ₀ + 256 in an embedding algebra on ℕ, against Qi's rank 1). So
   `rk` does move with the embedding, but it is the realization size restated, not a new invariant.
   The link from `span` to `rk` is **paper**: `span` lives in `EmbeddingAlgebra ℕ`, `rk` in a
   `LevelSystem`, and no map between them is formalized.
3. The extension has no element of rank ω (`rank_blind_to_application`, `no_omega_chain_below`;
   Lean). Candidate A has patterns of limit rank (**reading** of `raw_theorem_O` and `case_node`;
   not instantiated here). **Paper** consequence: under any labelling, agreement must fail at the
   first limit pattern taken together with its descendants `E(m)`, provided those have strictly
   increasing rank, which I expect for forest patterns but did not check.

## 3. General theorem

`rank_blind_to_application` is the general statement and it is proved. It is a theorem about the
existing lift, not about Candidate A: it shows that `Prec` as defined carries no application
content in the tables, so the lane's question cannot be answered with it. The sharp negative
statement the steering note asks for ("the ordinal side of Candidate A can never carry
large-cardinal information") is **not** established and is not suggested by these results.

**Reading / conjecture.** The cause is that `Prec` compares the *critical point* of the last term
where Qi's Def. 2.28 (as described in the draft) compares the *last cardinal* of the pattern. With
critical points, clause two asks for `crit (y·c) = crit y`, which is impossible. I did not re-read
Qi's text; this diagnosis rests on the docstrings and draft §3.2–3.3.

## 4. Build status and axioms

`timeout 1500 lake build LogicUnity.CrossRepo.AppRank` from `lean/`: **built**, 3020 jobs, no
errors, no warnings from this file. No `sorry`, no `native_decide`, no `axiom`. `decide` is used
only on closed statements about `succPat 0..3`.

`#print axioms` (all 22 lines at the end of the file): `[propext, Classical.choice, Quot.sound]`
for every listed theorem, except `crit_app_ne`, `p1_theta_strictMono` (`[propext]`) and
`succPat_literal`, `succPat_prefixes` (no axioms).

## 5. What failed, and limits

- Nothing failed to build beyond two name fixes (`zero_le`, deprecated `nat_lt_omega0`).
- **Not done: a labelling that is a realization.** `Labelling` records only the level of the label.
  A realization of p₁ by one-generator terms would need table levels above 256 and its existence
  is open (A-R1003, last paragraph). The witnesses `laverCritLabelling` / `laverTopLabelling` are
  labellings, not realizations; they show the theorems are not vacuous as stated, nothing more.
- **Not checked: non-projective level systems.** Without `Projective`, clause two may be live; I
  have no example either way.
- **"Qi's sequence"** was read as the chain of root-row successors. If another sequence was meant,
  p₂ and p₃ here are the wrong patterns; p₁ is unaffected.
- `succPat_prefixes` is checked for p₃ only (enough for the halting condition), not for all `n`.

## 6. Single next step

Repair the lift before asking the question again: add the last cardinal to the labelled object
(a pair of a term and a top level, ordered by top level first and by "`x = y·c`" second), check
that clause two is then satisfiable in `A_3`–`A_5` by `decide`, and test it on the first limit
pattern `base ++ [(0,1,2,3,4)/2, (0,1,2,3,4,5)/3]` against its descendants `E(m)`. That is the
first place where the application clause can change a rank, and `no_omega_chain_below` shows the
current `Prec` cannot represent it.
