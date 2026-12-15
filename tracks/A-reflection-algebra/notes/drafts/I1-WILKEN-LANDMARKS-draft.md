# I1 — Wilken 2021 landmarks for pure R₂, checked against the PDF (draft)

Source: G. Wilken, *Pure Σ₂-elementarity beyond the core*, APAL 172 (2021) 103001; arXiv 1710.01870v5.
PDF: `projects/inverse/logic-lineages/gunnar-wilken/papers/2021-pure-sigma2-elementarity-beyond-the-core.pdf`
(76 pp.; printed page number = PDF page number). OCR text in `../text/` is for locating passages only: it loses
sub- and superscripts (details in §7).

Status: read-only verification, 2026-12-15. All quotes below come from the PDF page images. Where I recomputed a value by
hand from the definitions, the derivation is written out so that a Lean lane can follow it step by step.
Convention throughout: τ = 1 is suppressed, ϑ = ϑ₀, Ω = ϑ₁(0). E is the class of epsilon numbers, P the additive
principal numbers, M the multiplicative principal numbers.

---

## 0. Notation the targets depend on (exact, with pages)

- **R₂ and ≤ᵢ** (p. 5): `α ≤ᵢ β :⇔ (α; ≤, ≤₁, ≤₂) ⪯_{Σᵢ} (β; ≤, ≤₁, ≤₂)`, defined simultaneously by induction on β.
  Succ₁(α) is "a closed interval", and Succᵢ(α) is closed under limits for i = 1, 2 (p. 5).
- **lh** (p. 2 for R₁; p. 55 for R₂): "lhᵢ(α) denotes the maximum of Succᵢ(α) if that exists and ∞ otherwise,
  lh := lh₁ … lhᵢ(α) is not defined to be the maximum β such that α ≤ᵢ α + β but rather to be the maximum β such
  that α ≤ᵢ β". **This is an absolute endpoint, not a length offset.**
- **α-≤ᵢ-minimal** (Remark 3.38, p. 28): "an ordinal β ≥ α is called α-≤ᵢ-minimal if γ ≤ α for any γ such that γ <ᵢ β".
- **logend, log** (p. 8): "logend(α) is defined to be 0 if α = 0 and αₙ if α =_CNF ω^{α₁} + … + ω^{αₙ}. For α ∈ P₀ we
  also write log(α) instead of logend(α)." So logend(1) = 0, logend(ω) = 1, logend(ω²) = 2, logend(ε) = ε.
- **ζ, degree of limit-point thinning** (Def. 2.42, p. 15): for α = ϑ^τ(Δ+η),
  `ζ^τ_α := logend(η) if η < sup_{σ<η} ϑ^τ(Δ+σ); 0 otherwise.`
- **λ, cofinality operator** (Def. 2.45, p. 16): for α = ϑ^τ(Δ+η) > τ,
  `λ^τ_α := ι_{τ,α}(Δ) + ζ^τ_α if α ∈ E; ζ^τ_α otherwise.`
  Here ι_{τ,α} turns subterms < α into parameters and replaces ϑ_{k+1} by ϑ_k (with ϑ₀ = ϑ^α), so ι(Ω) = ϑ^α(0) = α.
- **χ, indicator** (Def. 3.3, p. 21): χ^τ(ξ) := 0 for parameters ξ < τ; χ^τ(τ) := 1; χ^τ(η+ξ) := χ^τ(ξ);
  χ^τ(ϑᵢ(Δ+η)) := χ^τ(Δ) if η = sup_{σ<η} ϑᵢ(Δ+σ) or logend(η) = 0, else χ^τ(Δ+η). χ̌ := 1 − χ.
- **μ** (Def. 3.6, p. 21): for α ∈ (τ, τ^∞) ∩ E, α = ϑ^τ(Δ+η) with Δ = Ω₁·(λ+k), λ ∈ Lim₀, k < ω:
  `μ^τ_α := ω^{ι_{τ,α}(λ) + χ^α(ι_{τ,α}(λ)) + k}`.
- **ϱ** (Def. 3.11, p. 22): for τ ∈ E and α < τ^∞ with logend(α) = λ + k:
  `ϱ^τ_α := τ · (λ + k ∸ χ^τ(λ))`.
- **Lemma 3.14 (p. 22)**, for α = ϑ^τ(Δ+η) ∈ (τ, τ^∞) ∩ E:
  a) `ι_{τ,α}(Δ) = ϱ^α_{μ^τ_α}` and hence `λ^τ_α = ϱ^α_{μ^τ_α} + ζ^τ_α`;
  b) `ϱ^α_β ≤ λ^τ_α` for every β ≤ μ^τ_α. For β < μ^τ_α such that χ^α(β) = 0 we even have `ϱ^α_β + α ≤ λ^τ_α`;
  c) if μ^τ_α < α then α ≤ λ^τ_α < α², otherwise max(E^{≤μ}) = max(E^{≤λ});
  d) if λ^τ_α ∈ E^{>α}, then μ^τ_α = λ^τ_α·ω when χ^α(λ^τ_α) = 1, and μ^τ_α = λ^τ_α otherwise.

## 1. The κ / dp / ν / o recursion (Wilken's notation)

This is everything needed to compute κ and lh below lh(ε_ω) = ε_ω·(ω+1)+1. That whole range lies inside
υ₁ = 1^∞ and inside the υ-segment (λ, m) = (0, 0). In every clause below, α₀ = 1 + υ₀ = 1.

### 1a. o on tracking sequences (Def. 3.35, p. 27) — only the clauses used here

For α⌢β ∈ λ-TS with β =_MNF β₁·…·β_k, set β′ := 1 if k = 1 and β′ := β₂·…·β_k otherwise:
1. "If α = () and β = 1 + υ_λ, then o((β)) := β."
2. "If α ≠ () and β₁ ≤ αₙ, then o(α⌢β) :=_NF o(α) · β."
3. "If β₁ ∈ E^{>αₙ}, k > 1, and β₂ ≤ μ_{β₁}, then … o(α⌢β) :=_NF o(h_{β₂}(α⌢β₁)) · β′."
4. Otherwise, n₀ := max({i | mᵢ > 1} ∪ {0}), and o(α⌢β) := β if n₀ = 0.

Theorem 3.36 (p. 28): ts : P → TS is a (<, <_lex)-isomorphism with inverse o.

### 1b. κ on additive principal indices (Def. 3.37, p. 28)

"ν^α_β := o(α⌢β)" for α⌢β ∈ λ-TS. For β ∈ P with β ≤ λ_{αₙ} (or β ≤ υ₁ if α = ()), with β =_MNF β₁·…·β_k
and β′ := (1/β₁)·β, define an auxiliary γ:
- **Case 1: β ≤ αₙ.**
  - Subcase 1.1: n > 0 and there is a maximal i ∈ [0, n−1] with αᵢ < β. Then γ := (υ_{λ+1},…,υ_{λ+m})⌢(α₁,…,αᵢ).
  - Subcase 1.2: otherwise. Then β ≤ α₀; take (ξ, l) ≤_lex-minimal with β ≤ υ_{ξ+l+1} and set γ := (υ_{ξ+1},…,υ_{ξ+l}).
- **Case 2: β > αₙ.** Then γ := α.

Writing γ = (γ₁,…,γ_r):
`κ^α_β := o(γ)·β′ if r > 0, β₁ = γ_r, and k > 1; o(γ⌢β) otherwise.`
The global function is κ_β := κ^α_β with α := (υ_{λ+1},…,υ_{λ+m}), so κ = κ^{()} below υ₁.

### 1c. κ on sums, and dp (Def. 3.43, p. 31)

κ^α: (1) `κ^α_0 := 0`; (2) `κ^α_β := κ^α_γ + dp_α(γ) + κ^α_δ for β =_NF γ + δ`.

dp_α:
1. `dp(υ_ξ) := 0`.
2. `dp_α(0) := 0, dp_α(1) := 0, and dp_α(αₙ) := 0 in case of α ≠ ()`.
3. `dp_α(β) := dp_α(δ) if β =_NF γ + δ`.
4. `dp_α(β) := dp_{α′}(β) if α ≠ () for β ∈ P ∩ (1, αₙ) where α = α′⌢αₙ`.
5. For β ∈ P^{>αₙ} \ E, let γ := (1/αₙ)·β and log(γ) =_ANF γ₁ + … + γ_m, and set
   `dp_α(β) := κ^α_{γ₁} + dp_α(γ₁) + … + κ^α_{γ_m} + dp_α(γ_m)`.
6. For β ∈ E^{>αₙ}, let γ := (υ_{λ+1},…,υ_{λ+m})⌢(α₁,…,αₙ,β) and
   `dp_α(β) := ν^γ_{μ^{αₙ}_β} + κ^γ_{λ^{αₙ}_β} + dp_γ(λ^{αₙ}_β)`.

### 1d. ν on all indices (Def. 3.44, p. 31), α ≠ (), with α := o(α)

1. `ν^α_0 := α`
2. `ν^α_β := ν^α_γ + κ^α_{ϱ^{αₙ}_γ} + dp_α(ϱ^{αₙ}_γ) + χ̌^{αₙ}(γ)·α if β = γ + 1`
3. `ν^α_β := ν^α_γ + κ^α_{ϱ^{αₙ}_γ} + dp_α(ϱ^{αₙ}_γ) + ν^α_δ if β =_NF γ + δ ∈ Lim`

### 1e. From κ/dp to lh

- p. 30, verbatim: "dp satisfies the equation κ_{α+1} = κ_α + dp(α) + 1 for α < υ₁, i.e. lh(κ_α) = κ_α + dp(α)".
  Second route: Def. 3.43 clause 2 gives κ_{α+1} = κ_α + dp(α) + κ_1, and κ_1 = 1. By the closed-interval property and
  forest property, every γ in (κ_α, κ_{α+1}) has κ_α as its ≤₁-root. Otherwise its root ρ < κ_α would satisfy
  ρ ≤₁ κ_α, which contradicts the ≤₁-minimality of κ_α.
- **Warning (p. 30):** the relativized dp_α "does not any longer characterize the ≤₁-reach of an ordinal". It stops where
  the component falls back onto a surrounding main line. **Read lh off global dp only.**
- The general formula is Corollary 4.6 b) (p. 73): `lh(α) = o_{n₀,m}(α) + dp_ς(τ_{n₀,m})` (or ∞ if
  o_{n₀,m}(α) ∈ Im(υ)), where (n₀, m₀) := gbo(α), m := m₀ ∸ 2 + 1, and ς := ers_{n₀,m}(α).
- ≤₂-successors, Corollary 4.6 a) Subcase 2.2 (p. 73), for m_n > 1: (i₀, j₀) := (n, m_n−1), τ := τ_{i₀,j₀},
  τ̃ := τ̃_{i₀,j₀}, ς := rs_{i₀,j₀}(α), ϱ := ϱ^τ_{τ_{n,m_n}}. Write `κ^ς_ϱ + dp_ς(ϱ) = τ̃·ν + ξ` with ξ < τ̃, and
  `η_max := ν ∸ χ^τ(τ_{n,m_n})`. Then `Succ₂(α) = {α + τ̃·η | η ≤ η_max}` and `lh₂(α) = α + τ̃·η_max`.
- Shortcuts: Corollary 3.47 (p. 32) gives `κ^α_{γ·ω} = (κ^α_γ + dp_α(γ))·ω` and
  `ν^α_{γ·ω} = (ν^α_γ + κ^α_{ϱ^{αₙ}_γ} + dp_α(ϱ^{αₙ}_γ))·ω`. Theorem 3.48 (p. 32) gives
  `κ^α_β = κ^α_{β̄+1}·δ` and `ν^α_β = ν^α_{β̄+1}·δ` for β ∈ P^{>αₙ} \ Im(υ), where δ := (1/β̄)·β.
- Below ε₀ this all reduces to Carlson's R₁ formula, Prop. 1.1 (p. 2): for α =_CNF ω^{α₁}+…+ω^{αₙ} < ε₀ with
  αₙ =_ANF ρ₁+…+ρ_m, `lh(α) = α + lh(ρ₁) + … + lh(ρ_m)`.

### 1f. Worked values below lh(ε_ω), each by two routes

| quantity | value | route 1 | route 2 |
|---|---|---|---|
| κ_β, β ∈ P, 1 < β < ε₀ | β | Def 3.37 Case 2 → o((β)) = β | lh agrees with Prop 1.1, e.g. lh(ω)=ω+1, lh(ω^ω)=ω^ω+ω+1, lh(ω^{ω+1})=ω^{ω+1}+ω+2 |
| κ_{ω+1} | ω+2 | Def 3.43(2): κ_ω+dp(ω)+κ_1 = ω+1+1 | R₁: lh(ω)=ω+1, so the next ≤₁-minimal ordinal is ω+2 |
| dp(ε₀) | ε₀·(ω+1) | clause 6: ν^{(ε₀)}_ω + κ^{(ε₀)}_{ε₀} + dp_{(ε₀)}(ε₀) = ε₀·ω + ε₀ + 0 | Succ₂(ε₀·ω) = {ε₀·ω, ε₀·(ω+1)} by Cor 4.6 |
| lh(ε₀) in R₂ | ε₀·(ω+1) | κ_{ε₀}+dp(ε₀) | consistent with p. 2 (lh(ε₀·(ω+1)) = ε₀·(ω+1)) and Lemma 3.2 |
| κ_{ε₀·ω} | ε₀·ω² | Cor 3.47: (ε₀ + ε₀(ω+1))·ω | Thm 3.48: κ_{ε₀+1}·ω = (ε₀(ω+1)+1)·ω; also Def 3.35 clause 3 with sk_ω(ε₀) = (ε₀, ω) |
| κ_{ε_ω} | ε_ω | Def 3.37 Case 2 → o((ε_ω)) = ε_ω (ts(ε_ω) = (ε_ω), n₀ = 0) | stated on p. 22 |
| ν^{(ε_ω)}_ω | ε_ω·ω | Def 3.35 clause 2: o((ε_ω))·ω | p. 22; also Def 3.44 clause 2 gives ν_n = ε_ω·(n+1) (cf. Remark 3.77: ((ε₀,1)) codes ε₀·2) |
| κ^{(ε_ω)}_{ε_ω+1} | ε_ω+1 | κ^{(ε_ω)}_{ε_ω} + dp_{(ε_ω)}(ε_ω) + κ^{(ε_ω)}_1 = ε_ω + 0 + 1 (κ^{(ε_ω)}_{ε_ω}: Subcase 1.1, i = 0, γ = (); κ^{(ε_ω)}_1: Subcase 1.2, o((1)) = 1) | — |
| dp(ε_ω) | ε_ω·(ω+1)+1 | clause 6: ε_ω·ω + (ε_ω+1) + dp_{(ε_ω)}(ε_ω+1), where the last term is dp(1) = 0 | — |
| **lh(ε_ω)** | **ε_ω·(ω+1)+1** | ε_ω + dp(ε_ω), with ε_ω + ε_ω·ω = ε_ω·ω absorbing | stated on p. 20 |

---

## 2. Claim 1 — least <₂-pair; R₁ = R₂ below ε₀·(ω+1) — VERIFIED

- p. 2: "in R₂ this isomorphic repetition of the interval [1, ε₀] with respect to additive translation holds only up to
  the ordinal ε₀·(ω+1), since the pointwise least <₂-pair is ε₀·ω <₂ ε₀·(ω+1) and hence lh(ε₀·(ω+1)) = ε₀·(ω+1), as
  was shown in [17]."
- p. 19 (Section 3, opening): "The ordinal ε₀·ω is the least supremum of an infinite <₁-chain, and it is therefore not
  surprising that the least <₂-pair of R₂ is ε₀·ω <₂ ε₀·(ω+1), see [17] and Theorem 3.8 of [61] for a direct proof.
  Note that therefore, R₁ and R₂ agree on the initial segment ε₀·(ω+1)."
- There is no numbered lemma for this in the 2021 paper. It cites [17] and [61], Thm 3.8.
- Recomputation: Cor 4.6 Subcase 2.2 for α = ε₀·ω, tc = ((ε₀, ω)), τ = τ̃ = ε₀, ς = (ε₀). Then
  ϱ = ϱ^{ε₀}_ω = ε₀·(1 ∸ 0) = ε₀, and κ^{(ε₀)}_{ε₀} + dp_{(ε₀)}(ε₀) = ε₀ = ε₀·1 + 0. So η_max = 1 ∸ χ^{ε₀}(ω) = 1, and
  Succ₂(ε₀·ω) = {ε₀·ω, ε₀·(ω+1)}. Lemma 3.2(2) then gives ε₀·(ω+1) ≰₁ ε₀·(ω+1)+1, because the sup of the
  ≤₂-successors of ε₀·ω below ε₀·(ω+1) is ε₀·ω. Hence lh(ε₀·(ω+1)) = ε₀·(ω+1).
- Scope: "initial segment ε₀·(ω+1)" means {β | β < ε₀·(ω+1)}, which is the safe reading. The ≤₁ relation in fact agrees on
  pairs inside [0, ε₀·(ω+1)], but ≤₂ does not, because the pair ε₀·ω <₂ ε₀·(ω+1) has its top at that endpoint. Do not
  state agreement "up to and including" for R₂ as a whole.
- "Least" is supported only by the text (twice) plus [17] and [61]. Lemma 3.1 (p. 19) gives the necessary condition:
  α <₂ β implies α is the sup of an infinite <₁-chain.

## 3. Claim 2 — κ_{ε_ω} = ε_ω and lh(ε_ω) = ε_ω·(ω+1)+1 — VERIFIED

- p. 22, after Lemma 3.14: "The ordinal ε_ω is the ε_ω-th ≤₁-minimal ordinal in R₂, κ_{ε_ω} = ε_ω, μ_{ε_ω} = ω,
  ν^{ε_ω}_ω = ε_ω·ω, ϱ^{ε_ω}_ω = ε_ω, ζ_{ε_ω} = 1, and λ_{ε_ω} = ε_ω + 1."
- p. 20: "While we still have μ_{ε_ω} = ω (but lh(ε_ω) = ε_ω·(ω+1)+1), …"
- Both are hand-recomputed in §1f. Also μ_{ε_ω}: ε_ω = ϑ(Ω+ω), so Δ = Ω = Ω₁·(0+1), giving μ = ω^{0+χ(0)+1} = ω.
- Counting convention: κ₀ = 0 and κ₁ = 1, so "ε_ω-th" is 0-indexed (κ enumerates 0 as the 0-th ≤₁-minimal ordinal).
  For infinite ε_ω the count is the same either way.

## 4. Claim 3 — φ(2,0)·ω² and its two <₂-successors; reconciliation with Lemma 3.2 — VERIFIED, no conflict

- p. 20: "the index μ_{φ(2,0)} = ω² leads to the least ordinal that has two <₂-successors, namely
  φ(2,0)·ω² <₂ φ(2,0)·(ω²+i), i = 1, 2."
- Recomputation. φ(2,0) = ϑ(Ω+Ω) (p. 4), so Δ = Ω·2, λ = 0, k = 2, and μ = ω^{0+0+2} = ω². Also ζ = 0, so
  λ_{φ(2,0)} = ι(Ω·2) = φ(2,0)·2. This agrees with Lemma 3.14a: ϱ^{φ}_{ω²} = φ·(2 ∸ χ(0)) = φ·2.
  In Cor 4.6 Subcase 2.2 for α = φ·ω² (tc ((φ, ω²))), the value κ^{(φ)}_{φ·2} + dp_{(φ)}(φ·2) = (φ+0+φ) + 0 = φ·2. So ν = 2,
  η_max = 2 ∸ χ^φ(ω²) = 2, and **Succ₂(φ·ω²) = {φ·ω², φ·(ω²+1), φ·(ω²+2)}**.
  It follows that lh(φ(2,0)) = φ·ω² + φ·2 + 0 = φ(2,0)·(ω²+2).
- **Lemma 3.2** (7.2 of [17], p. 20), verbatim: "1. In R₁ we have α ≤₁ α+1 ⇔ α ∈ Lim. 2. In R₂ we have
  α ≤₁ α+1 ⇔ α ∈ Lim & ∀β(β <₂ α ⇒ α = sup{γ < α | β ≤₂ γ})."
- **Reconciliation** (my reading; the paper does not spell it out):
  - For ε_ω, take α = ε_ω·(ω+1), with β = ε_ω·ω <₂ α. Then sup{γ < α | β ≤₂ γ} = β ≠ α. So Lemma 3.2 gives
    ε_ω·(ω+1) ≰₁ ε_ω·(ω+1)+1, and lh(ε_ω·(ω+1)) = ε_ω·(ω+1).
  - This does **not** contradict lh(ε_ω) = ε_ω·(ω+1)+1. The ordinal ε_ω·(ω+1)+1 is ≤₁-connected to ε_ω and to ε_ω·ω,
    **not** to ε_ω·(ω+1). The two are ≤₁-siblings under ε_ω·ω (≤₁ is a forest, and Succ₁(ε_ω) is an interval).
  - Theorem 4.2 a) confirms this directly. The paper's own example (p. 61) is tc(ε_ω·(ω+1)+1) = ((ε_ω, ω), (ε_ω+1)),
    with n = 2 and m_n = 1. So pred₁ = o_{n−1,m_{n−1}}(α) = o((ε_ω, ω)) = ε_ω·ω. Evaluating by Def 3.76 gives
    ε_ω·ω + κ^{(ε_ω)}_{ε_ω+1} = ε_ω·(ω+1)+1, which checks.
  - The "+1" comes from ζ_{ε_ω} = 1: λ_{ε_ω} = ϱ + ζ = ε_ω + 1 > ϱ = ε_ω. One extra relative ≤₁-component therefore sits
    beyond the top ≤₂-successor. For ε₀ and φ(2,0), ζ = 0, so λ = ϱ and no "+1" appears.
  - For φ(2,0) the same lemma gives φ·(ω²+1) ≰₁ φ·(ω²+1)+1 and φ·(ω²+2) ≰₁ φ·(ω²+2)+1. So the two <₂-successors are
    not ≤₁-related to each other, which is consistent with both being ≤₂-children of φ·ω².
  - A further check from the same page: for φ(ω,0), Cor 4.6 gives η_max = ω, so Succ₂(φ·ω^ω) reaches φ·(ω^ω+ω). Lemma 3.2
    then makes φ·(ω^ω+ω) ≤₁ its successor. This matches p. 20: "φ(ω,0)·ω^ω <₂ φ(ω,0)·(ω^ω+ω) <₁ φ(ω,0)·(ω^ω+ω)+1 =
    lh(φ(ω,0))", and also λ = φ·ω gives lh = φ(ω^ω+ω)+1.
- The **minimality** ("least ordinal with two <₂-successors") is text-only. Partial hand argument: within a chain of
  shape ((τ, ν)), η_max ≥ 2 needs ϱ^τ_ν ≥ τ·2, which needs logend(ν) ≥ 2. That needs μ_τ ≥ ω², which needs Δ ≥ Ω·2, so
  τ ≥ φ(2,0) and ν ≥ ω². I have not checked deeper chains.

## 5. Claim 4 — Core(R₂), κ on 1^∞, 1^∞ vs |KPℓ₀|, ψ(Ω_ω), Bachmann–Howard

- p. 6: "Core(R₂), the core of R₂, i.e. the union of pointwise minimal instantiations of all finite isomorphism types
  of R₂, was analyzed in [60] and shown to coincide (in domain) with the initial segment of the ordinals below 1^∞."
  Also: "any pure pattern of order 2 has a covering below 1^∞, the least such ordinal." This is cited to [17] and [60],
  not proved here.
- p. 4: "τ^∞ := T^τ ∩ Ω^{>τ}". The intersection T^τ ∩ Ω "for τ = 1 is the proof-theoretic ordinal of Π¹₁-CA₀". Also
  "sup{ϑ₀(…ϑₙ(0)…) | n < ω} is the proof-theoretic ordinal of ID_{<ω}, KPℓ₀, and Π¹₁-CA₀, and is the limit of
  expressibility of ordinals in terms of pure patterns of order 2".
- p. 5: "below the ordinal υ₁ = 1^∞ of KPℓ₀". So 1^∞ = υ₁ = T¹ ∩ Ω = |KPℓ₀| = |Π¹₁-CA₀| = |ID_{<ω}| =
  sup_n ϑ₀(ϑ₁(…ϑₙ(0)…)). The paper never writes "|KPℓ₀|" with bars, but this equality is supported by two sentences on p. 4.
- **ψ(Ω_ω): not in the paper.** Wilken uses only ϑ-notation. Identifying 1^∞ with Buchholz's ψ₀(Ω_ω) is outside
  knowledge (the standard value of |Π¹₁-CA₀|) and needs its own citation.
- Bachmann–Howard (p. 4): "ϑ₀(ϑ₁(ϑ₂(0))) = ϑ₀(ε_{Ω+1}) denoting the Bachmann-Howard ordinal". It is far below 1^∞.
  p. 4 also says: "|IDₙ| = ϑ₀(ϑ₁(…(ϑ_{n+1}(0))…)). For n < ω the ordinal ϑ₀(ϑ₁(…(ϑ_{n+1}(0))…)) is equal to the least
  ≤₁-predecessor of the pointwise minimal <₂-chain of (n+2)-many ordinals".
  p. 21: BH "is the least <₁-predecessor of the least <₂-chain of the form β <₂ γ <₂ δ", with μ_BH = ι(ε_{Ω+1}) = ε_{BH+1},
  β = ν^{BH}_{ε_{BH+1}} = ε_{BH+1}, γ = ε_{BH+1}·ω, and δ = ε_{BH+1}·(ω+1).
  - Cross-check n = 0: ϑ₀(ϑ₁(0)) = ε₀ is the least ≤₁-predecessor of ε₀·ω <₂ ε₀·(ω+1). This is consistent with Claim 1.
  - Cross-check μ_BH by Def 3.6: Δ = ε_{Ω+1} = Ω·ε_{Ω+1}, so λ = ε_{Ω+1} and k = 0. ι(λ) = ε_{BH+1}, with χ = 0. This is
    consistent with Lemma 3.14d (λ_BH = ε_{BH+1} ∈ E^{>BH}, χ = 0, so μ = λ).
- Remark 3.38 (p. 28), verbatim: "The restriction of the global κ-function of R₂ to the initial segment 1^∞ = υ₁
  enumerates all ≤₁-minimal ordinals, the largest one being υ₁." The remark says these statements "follow from our
  results in Section 4". Corroboration: Theorem 4.2 a) (p. 55–56) states "α is υ_λ-≤₁-minimal ⇔ (n, m_n) = (1,1)".
  Also "Note that κ as defined here acts as the identity on Im(υ)", and υ₁ <₁ ∞, so [υ₁, ∞) is the last
  ≤₁-component.

## 6. Claim 5 — λ examples and Theorem 4.2(a) Subcase 1.1.2.2 — VERIFIED

- p. 16, right after Def. 2.45: "Easy examples are λ_{ε₀} = ε₀, λ_{ε₁} = ε₁, while λ_{ε_ω} = ε_ω + 1 and
  λ_{ε_{ω²}} = ε_{ω²} + 2". (The OCR renders the last one as "λεω2 = εω2 + 2".)
- Recomputation via Def. 2.42/2.45, using ϑ(Ω+ξ) = ε_ξ for ξ < φ(2,0) (p. 4: "ϑ₀(Ω+ε₀) = ε_{ε₀}"):
  - ε₀ = ϑ(Ω+0): sup over ∅ is 0, so ζ = 0 and λ = ε₀.
  - ε₁: η = 1 < ε₀, so ζ = logend(1) = 0 and λ = ε₁.
  - ε_ω: ω < ε_ω, so ζ = 1 and λ = ε_ω + 1.
  - ε_{ω²}: ζ = logend(ω²) = 2, so λ = ε_{ω²} + 2.
  - Second route, Lemma 3.14a: λ = ϱ^α_{μ_α} + ζ with μ = ω and ϱ^α_ω = α in all four cases.
- **Theorem 4.2** (cf. 7.9 of [17]), pp. 55–56. Part a): "α is υ_λ-≤₁-minimal ⇔ (n, m_n) = (1,1)". The greatest
  <₁-predecessor is pred₁(α), with five cases:
  - υ_λ, if (n, m_n) = (1,1) and υ_λ ∈ (0, α_{1,1});
  - o_{n−1,m_{n−1}}(α), if m_n = 1 and n > 1;
  - o(α[ξ]), if m_n > 1, α_{n,m_n} = ξ+1, and χ^{τ_{n,m_n−1}}(ξ) = 0;
  - o(me(α[ξ])), under the same conditions but with χ = 1;
  - 0, otherwise.

  Part b) gives ≤₂-minimality "⇔ m_n ≤ 2 and τ⋆_n = 1", with pred₂ by cases.
- Subcase 1.1.2.2 lies in the proof (Case 1: m_n = 1; Subcase 1.1: α_{n,1} = ξ+1; then the step δ <₁ α). It is on
  pp. 62–63. Its condition, verbatim: "1.1.2.2: ξ ≥ σ. Then, as ξ < λ^σ, we have λ^σ > σ, which implies σ ∈ Lim(E),
  and ρ_{n−1} > ξ+1 > σ, which entails α_{n−1,m_{n−1}} ∈ Lim, hence τ > 1 and α′ is a successor ordinal." It uses
  Lemma 2.49 to choose an epsilon number ρ ∈ (σ̄, σ), sets `δ̃ := α⋆⌢(ρ, π(τ))` with π := π_{ρ,σ}, and base-transforms
  from ρ to σ.
- p. 61, verbatim: "An instructive example for Subcase 1.1.2.2 is α = ε_ω·(ω+1)+1, tc(α) = ((ε_ω, ω), (ε_ω+1)), and
  for the easier (non-critical) Subcase 1.1.2.1 the example α = ε_ω·ω + ε₀·(ω+1)+1, tc(α) = ((ε_ω, ω), (ε₀+1))".
  - Check: σ = τ_{1,1} = ε_ω and ξ = ε_ω, so ξ ≥ σ and ξ < λ_{ε_ω} = ε_ω+1 both hold. This is exactly the ζ = 1 case of
    Claims 3 and 5.
  - For 1.1.2.1, ξ = ε₀ < σ.
  - Both tracking chains evaluate correctly by Def. 3.76: ε_ω·ω + (ε_ω+1) and ε_ω·ω + ε₀(ω+1)+1.
  - Subcase 1.1.1 examples (p. 61): α = ω+1 with tc ((ω),(1)), and α = ε₀·ω² + ε₀·(ω+1)+1 with tc ((ε₀·ω),(ε₀+1)).
    Here ε₀·ω is a κ-index, and κ_{ε₀·ω} = ε₀·ω² per §1f.

## 7. OCR discrepancies (text file vs PDF)

The OCR flattens every sub- and superscript, and the order of the flattened pieces is unreliable. These are the
load-bearing ones:

1. **p. 4 (line 196): "ϑ0(Ω2) = Γ0 where … Ω2 = ϑ1(ϑ1(0))".** The PDF has **Ω²** (Omega squared), not Ω₂. So
   Γ₀ = ϑ₀(Ω²) with Δ = Ω·Ω, which gives μ_{Γ₀} = ω^{Γ₀+χ^{Γ₀}(Γ₀)} = ω^{Γ₀+1} = Γ₀·ω (p. 20). That is consistent only
   with the Ω² reading.
2. p. 16 (line 962): "λεω2 = εω2 + 2" means λ_{ε_{ω²}} = ε_{ω²}+2.
3. p. 20 (line 1212): "µϕ(2,0) = ω 2" and "ϕ(2, 0) · ω 2 <2 ϕ(2, 0) · (ω 2 + i)" mean ω². Also "Γ20" means Γ₀².
4. Def. 3.6 (line 1287): the χ superscript α is displaced to the line above. The correct form is
   μ^τ_α := ω^{ι_{τ,α}(λ)+χ^α(ι_{τ,α}(λ))+k}.
5. Def. 3.11 (line 1325): "∸" is split across lines. The correct form is ϱ^τ_α := τ·(λ + k ∸ χ^τ(λ)).
6. Lemma 3.14 a) (line 1340): the formula is garbled. The correct form is ι_{τ,α}(Δ) = ϱ^α_{μ^τ_α}, λ^τ_α = ϱ^α_{μ^τ_α} + ζ^τ_α.
   The example in lines 1358–1359 reads "νωεω", "̺εωω", which mean ν^{ε_ω}_ω and ϱ^{ε_ω}_ω.
7. Def. 3.43 clause 6 (lines 1920–1925): the OCR "νµγαn + κγλαn + dpγ (λα β)" is
   ν^γ_{μ^{αₙ}_β} + κ^γ_{λ^{αₙ}_β} + dp_γ(λ^{αₙ}_β).
8. Def. 3.44 clauses 2–3 (lines 1933–1942): the ϱ^{αₙ}_γ subscripts are scattered. See §1d for the PDF form.
9. Theorem 1.8 (line 343): "υι−·1" means υ_{ι∸1}.
10. Footnote on p. 1: "Pure Σ -elementarity" has lost the subscript 2. Cosmetic.

## 8. Places where the PDF itself is loose (both sides quoted; proposed fix is my reading)

1. **p. 8, a dangling fragment.** The text reads "We write α | β if β is a (possibly zero) multiple of α, i.e.
   ∃ξ (β = α·ξ). i.e. α₁ if α > 0 and 0 otherwise. logend(α) is defined …". The second "i.e." clause defines nothing;
   a definition has been lost. *My reading:* it was a leading-exponent operator, something like "logbeg(α) := α₁ if
   α > 0 and 0 otherwise". None of the targets here use it, but check before relying on any operator not defined
   elsewhere.
2. **Remark 3.38 (p. 28): "restriction … to the initial segment 1^∞ = υ₁ enumerates all ≤₁-minimal ordinals, the largest
   one being υ₁".** But υ₁ ∉ {β | β < υ₁}. Def. 3.37 takes β ≤ υ₁, and κ_{υ₁} = υ₁. *My reading:* κ↾(υ₁+1) enumerates
   the ≤₁-minimal ordinals ≤ υ₁, and its restriction to υ₁ enumerates those < υ₁.
3. **"ε_ω is the ε_ω-th ≤₁-minimal ordinal" (p. 22)** depends on 0-indexing (κ₀ = 0 counts 0 as minimal). It is harmless
   for limit indices but matters for finite ones: κ₁ = 1 is the "1st", κ₂ = 2, and κ_{ω+1} = ω+2.
4. **p. 4 vs p. 21:** p. 4 says the "least ≤₁-predecessor" of the minimal <₂-chain, while p. 21 says the "least
   <₁-predecessor" for BH. These are not in conflict (the least element of a nontrivial ≤₁-chain is its root), but a
   Lean statement should pick one form. *My reading:* use <₁.
5. **Claim 1's "agree on ε₀·(ω+1)"** is true only as the half-open segment (see §2). Not an error, but easy to over-state.
6. No inconsistency found between Lemma 3.2 and the ε_ω or φ(2,0) examples (§4), between the λ examples and
   Def 2.42/2.45 plus Lemma 3.14a (§6), or between the μ examples and Def 3.6 (ε₀, ε_ω, φ(2,0), φ(ω,0), φ(ε₀,0), Γ₀, BH
   all recompute correctly).

## 9. Safe Lean targets vs needs care

**Safe** (each corroborated by two routes: a stated example plus a definition, or a hand recomputation):
- λ_{ε₀} = ε₀, λ_{ε₁} = ε₁, λ_{ε_ω} = ε_ω+1, λ_{ε_{ω²}} = ε_{ω²}+2 (Def 2.42/2.45 and Lemma 3.14a).
- μ_{ε₀} = μ_{ε_ω} = ω, μ_{φ(2,0)} = ω², μ_{φ(ω,0)} = ω^ω (Def 3.6 and p. 20).
- κ_{ε_ω} = ε_ω; ν^{(ε_ω)}_ω = ε_ω·ω; ϱ^{ε_ω}_ω = ε_ω; ζ_{ε_ω} = 1 (Defs 3.37/3.35/3.11/2.42 and p. 22).
- lh(ε_ω) = ε_ω·(ω+1)+1 (Def 3.43 clause 6 with the p. 30 identity, and p. 20).
- Succ₂(ε₀·ω) = {ε₀·ω, ε₀·(ω+1)}, Succ₂(ε_ω·ω) = {ε_ω·ω, ε_ω·(ω+1)}, and
  Succ₂(φ(2,0)·ω²) = {φ(2,0)·ω², φ(2,0)·(ω²+1), φ(2,0)·(ω²+2)} (Cor 4.6 with Lemma 3.14 or the p. 20 text).
- lh(ε₀·(ω+1)) = ε₀·(ω+1) and lh(ε_ω·(ω+1)) = ε_ω·(ω+1) (Lemma 3.2(2) and Cor 4.6; p. 2 for ε₀).
- pred₁(ε_ω·(ω+1)+1) = ε_ω·ω (Theorem 4.2a with the p. 61 tc example, and Lemma 3.2).
- κ_{ε₀·ω} = ε₀·ω² (Cor 3.47 and Thm 3.48).
- The R₁ recursion below ε₀ (Prop 1.1) agrees with κ/dp (spot-checked on ω, ω+1, ω^ω, ω^{ω+1}).
- The identity lh(κ_α) = κ_α + dp(α) for α < υ₁ (p. 30, plus the forest/interval argument in §1e).

**Needs care:**
- The minimality statements: "least <₂-pair" (text plus [17] and [61] only) and "least ordinal with two <₂-successors"
  (text plus a partial argument only).
- lh(ε₀) = ε₀·(ω+1) in R₂. I derived this; the paper never states it (it states lh(ε₀·(ω+1))).
- The R₁ = R₂ agreement: state it on the open segment < ε₀·(ω+1) only.
- 1^∞ = |KPℓ₀| is supported (pp. 4–5) but rests on cited external results. **1^∞ = ψ₀(Ω_ω) is not in the paper.**
- Core(R₂) = 1^∞ and "κ↾1^∞ enumerates all ≤₁-minimal ordinals" are cited ([60] and Section 4) and carry the
  endpoint issue in §8.2.
- The Cor 4.6 recomputations assume unit 1⋆ = (1,0), hence rs_{1,1}((τ, ν)) = (τ). That is my reading of Def 3.59/3.74.
  Def 3.59 was not fully re-read.
- Any use of relativized dp_α as a reach/lh (the p. 30 warning).
