# F4 — deciding σ = sup_n B(n) in pure R₂: REPORT

2026-12-15 · Fable 5.2 via claudep, round F4.

**Outcome.** σ is **not** proved exactly. Halting condition met in its minimum form:
a strictly improved Lean lower bound, the exact candidate **σ = ε_{ω^ω}** (hand, from Wilken's
classification), and the two precise missing lemmas, packaged as hypotheses of a Lean theorem
whose conclusion is σ = ⨆ E(n+1). No disagreement with Wilken found. No existing file edited.

Grades: **[Lean]** compiled here, no `sorry`/`native_decide`, axioms `propext, Classical.choice,
Quot.sound`. **[paper]** printed in Wilken 2021 (page given). **[hand]** my recomputation from
Wilken's definitions; "two routes" or "one route" stated each time. **[conj.]** not established.

## 1. File and build

| file | lines | build |
|---|---|---|
| `lean/LogicUnity/CrossRepo/RnSigmaExactLower.lean` | 203 | `lake build LogicUnity.CrossRepo.RnSigmaExactLower` — ok (3687 jobs) |

10 `#print axioms` lines at the end of the file, all `[propext, Classical.choice, Quot.sound]`.
No `sorry`, `native_decide` or `axiom` in the file.

## 2. Lean results (namespace `LogicUnity.CrossRepo.RnSigmaExact`)

All for every `hR : presents (· ≤ 2) false rows`; `eT = ε₀`, `B n = RnLimitRowCode.value n`,
σ = `iterationSup`, `R_k = rootMin rows k`.

### 2a. Improved lower bound [Lean]

```lean
theorem e_omega_sq_lt_rootMin_two_mul (hR) : eT * ω ^ (ω ^ 2) < rootMin rows 2 * ω
theorem e_omega_sq_mul_pow_le (hR) : ∀ j : ℕ,
    eT * ω ^ (ω ^ 2) * (ω ^ ω) ^ j ≤ rootMin rows (j + 2) * ω
theorem rootMin_lt_sibling_one (hR) {k : ℕ} (hk : 0 < k) : rootMin rows k < B 1
theorem e_omega_sq_sq_le_sibling_one (hR) : eT * ω ^ (ω ^ 2) * ω ^ (ω ^ 2) ≤ B 1
theorem e_omega_sq_sq_omega_le_sigma (hR) :
    eT * ω ^ (ω ^ 2) * ω ^ (ω ^ 2) * ω ^ ω ≤ iterationSup
theorem old_bound_lt_new :
    eT * ω ^ (ω ^ 2 + ω) < eT * ω ^ (ω ^ 2) * ω ^ (ω ^ 2) * ω ^ ω
theorem old_bound_lt_sigma (hR) : eT * ω ^ (ω ^ 2 + ω) < iterationSup
```

In words: **ε₀·ω^(ω²·2) ≤ B(1)** and **ε₀·ω^(ω²·2+ω) ≤ σ**, strictly above the previous
ε₀·ω^(ω²+ω) ≤ σ (which is now a strict inequality). The bound is written as a product
`ε₀·ω^(ω²)·ω^(ω²)·ω^ω`; the collapse to a single exponent is ordinary `opow_add` and was not
restated.

Route: every shared root `R_k` lies below `B(1)` (`chain`: `W(k,0) = R_k + T_k < B(1)`);
`R_k·ω^ω ≤ R_(k+1)` (`rootMin_succ_ge_omega_pow`); `ε₀·ω^(ω²) < W(2,0) ≤ R_2·ω`. Taking the
supremum over k gives the factor `(ω^ω)^ω = ω^(ω²)`.

This is a modest gain and it is the ceiling of this route: by hand (§3d) `R_k = ε₀^k`, so
the true supremum of the `R_k` is `ε₀^ω`, still far below `B(1)`.

### 2b. Exactness reduction [Lean, conditional — hypotheses are the missing lemmas]

```lean
theorem iterationSup_le_of_upper (hR) (E : ℕ → Ordinal) (hpos : ∀ n, 0 < E n)
    (hU : ∀ n, 1 ≤ n → rows 1 (E n) (E n * (ω + 1) + n) ∧
      rows 2 (E n * ω) (E n * (ω + 1)) ∧ rows 1 (E n * ω) (E n * (ω + 1) + n))
    (hA : ∀ n, 1 ≤ n → E n * (ω + 1) + n < E (n + 1)) :
    iterationSup ≤ ⨆ n, E (n + 1)
theorem iSup_le_iterationSup_of_exclusion (hR) (E : ℕ → Ordinal)
    (hL : ∀ n, 1 ≤ n → ∀ r c b, r < c → c < b → rows 1 r (b + n) →
      rows 1 c (b + n) → rows 2 c b → E n ≤ b) :
    (⨆ n, E (n + 1)) ≤ iterationSup
theorem iterationSup_eq_iSup_of_landmarks (hR) E hpos hU hL hA :
    iterationSup = ⨆ n, E (n + 1)
```

Nothing here is claimed about any particular `E`. With `E n = ε_{ω^n}`: (A) is ordinal
arithmetic (the next ε-number is closed under `·(ω+1)+n`), and `⨆ ε_{ω^(n+1)} = ε_{ω^ω}` by
normality — both elementary, neither formalized here.

## 3. Hand determination of B(n) and σ

### 3a. What Cor. 4.6 says (re-read from the PDF, pp. 72–73)

- a) Subcase 2.1: `m_n = 1` ⇒ `Succ₂(α) = {α}`. Subcase 2.2: `m_n > 1`, τ := τ_{n,m_n−1},
  ϱ := ϱ^τ_{τ_{n,m_n}}, `κ^ς_ϱ + dp_ς(ϱ) = τ̃·ν + ξ`, ξ < τ̃, `η_max := ν ∸ χ^τ(τ_{n,m_n})`,
  `Succ₂(α) = {α + τ̃·η | η ≤ η_max}`. [paper, p. 73]
- b) `lh(α) = o_{n₀,m}(α) + dp_ς(τ_{n₀,m})` with `(n₀,m₀) = gbo(α)`, `m = m₀ ∸ 2 + 1`,
  ς = ers_{n₀,m}(α). [paper, p. 73]. Def. 4.5 (gbo) is on p. 72; **I did not re-read the
  definition of `cml`** (critical main line index) that gbo depends on.

So a `<₂`-source is exactly an α whose tracking chain ends in a ν-index: last component
`(…, τ, α_{n,m_n})` with τ ∈ E.

### 3b. Everything below φ(2,0) is tame [hand, one route]

For τ = ϑ(Ω+η) = ε_η < φ(2,0): Δ = Ω, so `μ_τ = ω^{0+χ(0)+1} = ω` (Def 3.6; printed for ε₀,
ε_ω on pp. 20, 22). `μ_τ ≥ ω²` needs Δ ≥ Ω·2, i.e. τ ≥ φ(2,0) (printed: "least ordinal with
two `<₂`-successors", p. 20). Hence below φ(2,0):

1. every ν-index is ω, so every `<₂`-source c has tracking chain ending in `(τ, ω)`;
2. `ϱ^τ_ω = τ·(1 ∸ χ^τ(0)) = τ`, `κ^ς_τ + dp_ς(τ) = τ̃` (Def 3.37 Subcase 1.1; Def 3.43(2)),
   so ν = 1, ξ = 0, `χ^τ(ω) = 0`, `η_max = 1`: **c has exactly one `<₂`-successor, b = c + τ̃**;
3. `λ_τ = τ + ζ_τ` with `ζ_τ = logend(η) < τ` (Def 2.42/2.45), so no ε-number lies in
   `(τ, λ_τ]`: chains never nest upward, and by Def 3.43(4) every `dp` of a smaller ε-number
   inside a component is the global one;
4. by Def 3.43(6), with γ the reference sequence through τ,
   `lh(c) = c + κ^γ_{τ+ζ} + dp_γ(τ+ζ) = c + τ̃ + κ_ζ + dp(ζ) = b + lh-offset(ζ_τ)`,
   where `κ_ζ + dp(ζ) = j` if ζ = j < ω, and `≥ ω+1` if ζ ≥ ω.

Step 4 assumes `gbo(tc(c)) = (n, m_n)`, i.e. no critical main line, for chains ending in
`(τ, μ_τ)`; that is the part resting on the un-re-read `cml`.

**So below φ(2,0): c <₂ b and c ≤₁ b+n (n ≥ 1) hold iff tc(c) ends in (τ, ω) with
ζ_τ ≥ n, i.e. τ = ε_η with logend(η) ≥ n.** The least such τ is ε_{ω^n}; the least c with
that τ is τ·ω (chain `((τ, ω))`); b = τ·(ω+1). The predecessor r is free (take r = τ).

### 3c. Values

| quantity | value | grade |
|---|---|---|
| B(0) | ε₀·(ω+1) | [Lean] (`RnFirstPairIntegration`) |
| B(1) ≤ | ε_ω·(ω+1)+1 | [paper + hand, two routes]: lh(ε_ω) printed p. 20, recomputed by Def 3.43(6); pair by Cor 4.6 a) |
| B(2) ≤ | ε_{ω²}·(ω+1)+2 | [hand] from the printed λ_{ε_{ω²}} = ε_{ω²}+2 (p. 16) through Def 3.43(6) |
| B(n) ≤ | ε_{ω^n}·(ω+1)+n, n ≥ 3 | [hand, one route] |
| B(n) ≥ the same, n ≥ 1 | exclusion, §3b | [hand, one route] |
| **σ** | **ε_{ω^ω}** | [hand]; = sup of the above |
| ν = lh(σ) | ε_{ω^ω}·(ω+1)+ω+1 | [hand, one route]; ζ = ω, κ_ω + dp(ω) = ω+1 |
| V(S_ω) | the same ordinal, so ν = V(S_ω) | [hand]; Lean has only ν ≤ V(S_ω) |

Of the brief's candidates: **ε_ω is out** (B(1) already exceeds it, given the exclusion);
**ε_{ω^ω} is the value**, agreeing with F3's conjecture. The witnesses sit below φ(2,0), so
restricting the exclusion to the tame region loses nothing.

### 3d. Consistency with existing Lean (none decisive)

B(n+1) successor ✓; B(k)·ω ≤ B(k+1) ✓; σ additively closed, closed under ·ω ✓;
σ ≤₁ σ+1, σ+2 and σ+1 < ν ✓ (lh(σ) = σ·(ω+1)+ω+1); ν ≤ V(S_ω) ✓ (equality by hand).
`R_k = ε₀^k` by hand (κ_{ε₀^k} via Thm 3.48, dp(ε₀^k) = ε₀·(ω+1)·k), consistent with the
Lean facts `ε₀^k ≤ R_k` under the encoder condition and `R_k·ω^ω ≤ R_(k+1)`.

## 4. Disagreements with Wilken

None. Every printed value used (μ_{ε_ω} = ω, λ_{ε_ω} = ε_ω+1, λ_{ε_{ω²}} = ε_{ω²}+2,
lh(ε_ω) = ε_ω·(ω+1)+1, Cor 4.6) is mutually consistent and consistent with all Lean
statements. No Lean statement contradicts the paper.

## 5. The missing lemmas, exactly

With `E n = ε_{ω^n}` (n ≥ 1), `iterationSup_eq_iSup_of_landmarks` needs:

- **(U_n)** `ε_{ω^n} ≤₁ ε_{ω^n}·(ω+1)+n`, `ε_{ω^n}·ω <₂ ε_{ω^n}·(ω+1)`,
  `ε_{ω^n}·ω ≤₁ ε_{ω^n}·(ω+1)+n`.
- **(L_n) — the exclusion.** For r < c < b with c <₂ b and r, c ≤₁ b+n: `ε_{ω^n} ≤ b`.

Neither is within reach of the present tree: its computed part of R₂ ends near
ε₀·ω^(ω²·2), and (U₁) alone needs R₂ up to ε_ω·(ω+1)+1.

## 6. Not done, limits, housekeeping

- No shift-theorem upper bound for σ was proved: there is no Lean `<₂`-pair with positive
  reach to shift, so `σ < V(S_ω)` remains the only Lean upper bound.
- The hand exclusion is one route and leans on `cml`/`ers` (Defs 4.5, 3.74/3.76), not re-read.
  By the user's two-route rule, only B(1) ≤ ε_ω·(ω+1)+1 qualifies as a Lean target today.
- Two compound shell commands were refused by the permission mode; redone with the Edit tool
  and a plain `lake build`. Nothing deleted, nothing committed, no network use. One failed
  build log sits in `/tmp` (session scratch).

## 7. Single next step

Prove the **nest lemma** in Lean (no ordinal arithmetic; same Σ₁-reflect / Π₂-lift technique
as `exists_rowOne_pair_above_of_rowTwo`): *if c <₂ b and c ≤₁ b+1, then for every k there are
`<₂`-pairs nested to depth k below c.* That turns (L₁) into "a depth-k nest has top ≥ ε_{k−1}",
an induction on k using the hard-wall shift, and would lift the Lean bound from
ε₀·ω^(ω²·2) to B(1) > ε_ω in one stroke.
