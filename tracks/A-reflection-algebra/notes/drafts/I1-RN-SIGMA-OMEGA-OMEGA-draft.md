# Level-m pairs and ε_{ω^ω} ≤ σ (pure R₂, II-3) — draft

2026-12-15 · claudep lane F8 · Lean: `lean/LogicUnity/CrossRepo/RnSigmaOmegaOmega.lean` (546 lines).

Grades: **PROVED** means a Lean theorem compiled here (`lake env lean` and
`lake build LogicUnity.CrossRepo.RnSigmaOmegaOmega` both pass, 3691 jobs; no `sorry`, no
`native_decide`; every `#print axioms` gives `[propext, Classical.choice, Quot.sound]`).
**CONJECTURE** means a statement that is not established.
The only hypothesis is `hR : presents (· ≤ 2) false rows`. No existing file was edited.

## Outcome

- **(L_n) for all n ≥ 1, PROVED.** If `c <₂ b` and `c ≤₁ b+n` with `n ≥ 1`, then `ε_{ω^n} ≤ c`.
  Neither the predecessor `r` nor its reach is used.
- **ε_{ω^ω} ≤ σ, PROVED.** Also `ε_{ω^n} < B(n)` for every n ≥ 1, PROVED.
- **σ = ε_{ω^ω} reduced to (U_n) alone, PROVED.** Hypotheses (L) and (A) and the supremum identity
  of F4's `iterationSup_eq_iSup_of_landmarks` are discharged. The upper witnesses (U_n) are not
  proved (see the last section).

## The idea: one reflect/lift round per level

Say a pair `c <₂ b` has **level m** if `c ≤₁ b+m`. Write `X ⊂ (c,b)` when a copy of the
pattern X lies strictly inside the interval. If (c, b) has level j+1 and X ⊂ (c,b), then
"(c, b) as a level-j pair around X" is a pattern that ends at `b+j < b+j+1`. Σ₁-reflection
(`c ≤₁ b+j+1`) puts copies of it cofinally below c. Π₂-lifting (`c <₂ b`) then puts copies
cofinally below b, so one copy lies inside (c, b). Iterating this inside a level-m pair gives,
for every `j < m`, every finite stack of level-j pairs around the inner pattern.

Index bookkeeping. `idx [] = 0` (bare pair), and `idx (m :: L) = idx L + ω^m` for a
level-m pair around a `Pat L`. A pair around a pattern of index ι thus has index ι + ω^m. For
the level-j stacks above, the indices `ι + ω^j·r` are cofinal in `ι + ω^m`. F7's rank argument
then turns "terms of all values below ε_{idx L} are cofinal below c" into `ε_{idx L} ∣ c`.
A level-n pair contains a bare pair (one more reflect/lift round), so it is a `Pat [n]` with
index ω^n.

## Lean statements (namespace `LogicUnity.CrossRepo.RnSigmaOmegaOmega`)

```lean
def Pat (rows) : List ℕ → Ord → Ord → Prop      -- head of the list = outermost level
  | []     => fun c e => (∃ b, (c < b ∧ rows 2 c b) ∧ b ≤ e) ∧ rows 1 c e
  | m :: L => fun c e => (∃ b, ((∃ e', (∃ c', c < c' ∧ Pat rows L c' e') ∧ e' < b) ∧ rows 2 c b)
                            ∧ b + m ≤ e) ∧ rows 1 c e
def Below : List ℕ → List ℕ → Prop    -- L₀, Below … L₀, and replicate r j ++ L₀ when m = j+1
theorem below_cofinal : ν < idx L → ∃ L', Below L' L ∧ ν ≤ idx L'
theorem key (hR) : Pat rows L c e → ∃ b ≤ e, c < b ∧ rows 2 c b ∧ ∀ L', Below L' L → Inside rows L' c b
theorem pattern_lemma (hR) …            -- F7's pattern nest lemma, with generators `gen L`
theorem exists_term (L) : β < ε_(idx L) → ∃ t, t.ok L ∧ β ≤ val t ∧ val t < ε_(idx L)
theorem dom (hR) …                      -- F7's domination, up to ≥ (this is enough)
theorem rank (hR) : val t = v → rows 1 x y → Cov rows t x y → ω ^ v ∣ x
theorem epsilon_le_source (hR) : Pat rows L c e → ε_ (idx L) ≤ c
theorem epsilon_omega_pow_le_source (hR) (hm : 1 ≤ m) (hcb : c < b) (h2 : rows 2 c b)
    (h1 : rows 1 c (b + m)) : ε_ (ω ^ m) ≤ c
theorem exclusion (hR) : ∀ n, 1 ≤ n → ∀ r c b, r < c → c < b → rows 1 r (b+n) →
    rows 1 c (b+n) → rows 2 c b → ε_ (ω ^ n) ≤ b            -- = F4's hypothesis (L)
theorem epsilon_omega_pow_lt_sibling (hR) (n) (hn : 1 ≤ n) : ε_ (ω ^ n) < B n
theorem epsilon_omega_omega_le_sigma (hR) : ε_ (ω ^ ω) ≤ iterationSup
theorem iSup_epsilon_omega_pow : (⨆ n, ε_ (ω ^ (n+1))) = ε_ (ω ^ ω)
theorem gap (n) : ε_(ω^n)·(ω+1) + n < ε_(ω^(n+1))                -- F4's hypothesis (A)
theorem sigma_eq_of_upper (hR) (hU : ∀ n ≥ 1, (U_n) for E n = ε_(ω^n)) : iterationSup = ε_ (ω ^ ω)
```

Differences from F7:

- Pair ends carry the reach. `b + m ≤ e` is made existential by m strictly increasing witnesses
  (`ex_addLe`).
- Generators are indexed by lists, and `t.ok L` admits only structural predecessors. So
  `exists_term` gives values that dominate, not exact values. The domination lemma and the rank
  lemma were adjusted to `β ≤ val s < val t`. Towers start from `ε_ι + 1` and use Mathlib's
  `epsilon_succ_eq_nfp` / `lt_nfp_iff`.
- F7 is reused only through its `Ex` calculus (`Ex.reflect`, `Ex.lift`, `Ex.comp`, `Ex.guard`) and
  its two divisibility lemmas.

## Cross-check with Wilken (two routes)

Route 1 is the Lean bound: no level-n pair lies below ε_{ω^n}. Route 2 is the digest
`I1-WILKEN-LANDMARKS-draft.md` §9. Its "safe" values are λ_{ε₀} = ε₀, λ_{ε₁} = ε₁,
λ_{ε_ω} = ε_ω+1 and λ_{ε_{ω²}} = ε_{ω²}+2 (Def 2.42/2.45 and Lemma 3.14a), with
Succ₂(ε_ω·ω) = {ε_ω·ω, ε_ω·(ω+1)}. These give a level-1 pair at (ε_ω·ω, ε_ω·(ω+1)) and a
level-2 pair at (ε_{ω²}·ω, ε_{ω²}·(ω+1)). Both sources are multiples of ε_{ω^n}, as
`epsilon_dvd_source` requires. **No disagreement found.** The PDF was not opened this round.

**CONJECTURE** (suggested by the index rule, and consistent with the four printed λ values):
for ν < ω^ω, ζ_{ε_ν} equals the exponent of the last Cantor-normal-form term of ν (0 for ν = 0).
For example, ζ_{ε_{ω+1}} = 0 and ζ_{ε_{ω·2}} = 1. This is not checked against the paper.

## What blocks σ = ε_{ω^ω}

The remaining hypothesis is **(U_n)**, the positive facts
`ε_{ω^n}·ω <₂ ε_{ω^n}·(ω+1)`, `ε_{ω^n}·ω ≤₁ ε_{ω^n}·(ω+1)+n` and `ε_{ω^n} ≤₁ ε_{ω^n}·(ω+1)+n`.
The smallest open case is n = 1: **`rows 2 (ε_ω·ω) (ε_ω·(ω+1))`** together with the two
reach facts.

The only ≤₂ upper witness in the tree is the first pair (`RnFirstPairWitness`). Its proof uses
the fact that row two is diagonal below ε₀·(ω+1), which reduces the Σ₂ check to pure R₁. Below
ε_ω·(ω+1) row two is far from diagonal: by this round, nests of level-0 pairs of every depth
lie there. So that method does not transfer. (U_1) needs a Σ₂ back-and-forth that respects
the ≤₂-pairs below it. This is a separate project and was not attempted.
