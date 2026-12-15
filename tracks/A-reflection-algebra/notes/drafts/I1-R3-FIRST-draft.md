# I-1 lineage II-7: first landmarks of pure R₃ (draft, 2026-12-15)

Opens lineage entry II-7 ("pure simultaneous R₃, its noninitial core and
proof-theoretic reach") in this repo. Lean: `lean/LogicUnity/CrossRepo/R3FirstReduct.lean`,
`R3FirstLaws.lean`, `R3FirstBound.lean` (615 lines). All three build with
`lake build`. They use no `sorry` and no `native_decide`; `#print axioms` shows only
propext / Classical.choice / Quot.sound. They are not yet imported by
`LogicUnity.lean`, because this lane edits no existing file.

Semantics: `OriginalProblems.Patterns.presents (· ≤ 3) false R` (pure R₃, rows
0–3 defined simultaneously by Σₖ-elementarity in the full language).

## 1. Landmarks extracted from Wilken (2020), "A glimpse of Σ₃-elementarity"

The PDF is `projects/inverse/logic-lineages/gunnar-wilken/papers/2020-a-glimpse-of-sigma3-elementarity.pdf`.
Page numbers are the printed book pages (Kahle–Rathjen, eds., pp. 415–441).

| # | Statement | Where | Grade |
|---|---|---|---|
| L1 | υ₀=0, υ_{ξ+1}=υ_ξ^∞ = T^{υ_ξ}∩Ω_{>υ_ξ}, υ_λ = sup. Here υ₁ = 1^∞ is the ordinal of KP₀/Π¹₁-CA₀ | Def 21.4, p. 420 | LITERATURE |
| L2 | Maximal <₂-chain of R₂ is (υ_ι)_{ι∈I}, I = {ι>1 not of form λ+1}. For ι∉I, υ_ι is υ_{ι∸1}-≤₁-minimal with no <₂-successor. υ_λ (λ limit) are exactly the sups of <₂-chains of limit type | Thm 21.5, pp. 421–422 | LITERATURE |
| L3 | Least pure-R₂ (and R_n, n≥2) <₂-pair: ε₀·ω <₂ ε₀·(ω+1). R₁ and R₂ agree on ε₀·(ω+1) | Thm 21.13, p. 429; p. 432 | PROVED in repo (A-R1032) |
| L4 | n<m: R_n and R_m agree below the least new pair | Lemma 21.7.5, p. 426 | PROVED here for m=n+1 (see §3) |
| L5 | α <₂ β ⇒ α is the sup of an infinite <₁-chain | Lemma 21.10, p. 427 | PROVED (already `Proofs.N61.strict_higher_incoming_rowOne`) |
| L6 | α <₃ β ⇒ α is the proper sup of its <₂-predecessors | Lemma 21.15, p. 431 | PROVED here |
| L7 | α <₃ β ⇒ α is a limit of points that are sups of <₂-predecessors, hence α ≥ υ_{ω²}. β has cofinal long <₂-chains ≤₁-connected to it, hence β = υ_ξ with ξ>ω², and least β = υ_{ω²+2} | p. 432 | first half PROVED; bounds LITERATURE |
| L8 | R₂ and R₃ agree on the initial segment υ_{ω²+2} | p. 421, p. 432 | LITERATURE (follows from L4 + L9) |
| L9 | **Least <₃-pair: υ_{ω²} <₃ υ_{ω²+2}** | Thm 21.16, p. 436 (proof pp. 436–439, via criterion Prop 21.14, p. 430) | LITERATURE |

**Analogue of "R₂ agrees with R₁ below the first <₂-pair":** rows ≤ 2 of R₃ agree
with R₂ on the initial segment up to the first <₃-target, υ_{ω²+2} (L4, L8). This is far
beyond R₂'s core bound υ₁ = 1^∞. Wilken stresses that the proof needs R₂ "in full
generality, not just up to its core" (p. 432).

### Corroboration (user caution about slips)

- **L4, possible slip or misreading.** As printed, Lemma 21.7.5 reads: "for the
  least β such that there exists an α with R_m ⊨ α <_n β we have R_n ∩ β = R_m
  (≤ᵢ)_{i≤n} ∩ β". With `<_n`, the case n=1, m=2 gives agreement only below the
  least <₁-target, which is tiny. The paper itself uses the lemma (p. 432: "R1 and R2
  therefore agree on the initial segment ε0·(ω+1)"; p. 432: "Below this ordinal R_n
  must therefore agree with R_2") with the least **<_{n+1}**-pair. Lean proves the
  `<_{n+1}` reading (`lower_agreement_of_diagonal`), which is the one the paper uses.
- **L7 wording.** p. 432 says α is "moreover, the supremum of infinite <₂-chains.
  The least such ... is υ_{ω²}". What the displayed Σ₃ sentence yields (and Lean
  proves, `third_source_limit_of_rowTwo_limits`) is that α is a *limit of points* that
  are sups of their <₂-predecessors. By L2 those points are the υ_λ, λ limit. Their least
  limit is υ_{ω²}, since λ = ω·k gives sup ω². The value υ_{ω²} checks both ways (index
  arithmetic from Def 21.4 / Thm 21.5, and the stated value), but "supremum of
  infinite <₂-chains" is loose phrasing.
- **L9 target.** ω²+1 ∉ I (it is λ+1), so υ_{ω²+1} is ≤₁-minimal over υ_{ω²}
  (Thm 21.5.2). ω²+2 ∈ I. This agrees with the p. 432 derivation of υ_{ω²+2}.

## 2. Lean results (all PROVED)

General laws for any `presents A ad R` (A ∋ 1, 2, 3 as needed, either additivity):
- `R3FirstLaws.row_succ_respects`: ≤_{i+1} respects ≤_i for every i ≥ 1 (Lemma 21.7.2).
- `R3FirstLaws.rowTwo_closed`: {β | x ≤₂ β} is closed at limits (Lemma 21.7.4).
- `R3FirstLaws.rowTwo_preds_related`: <₂-predecessors of a point form a <₂-chain.
- `R3FirstLaws.third_target_rowOne_cofinal`: a <₃-target is a limit of its <₁-predecessors (Π₃ transfer).
- `R3FirstLaws.third_source_rowTwo_cofinal`: **Lemma 21.15**.
- `R3FirstLaws.third_source_limit_of_rowTwo_limits`: L7, first half.

Initial reduct (`R3FirstReduct`):
- `lower_agreement_of_diagonal` / `lower_agreement_of_rowTargets`: for every n and
  either additivity, if row n+1 of a `(· ≤ n+1)` presentation is diagonal below T, then
  rows 0..n agree with any `(· ≤ n)` presentation at every target ≤ T. This generalizes
  `RnInitialReduct` (n=1).
- `lower_two_agreement_of_rowTargets`: the pure-R₃ case, against canonical pure R₂.

Numeric (`R3FirstBound`, pure R₃):
- `rowTwo_targets`: every proper <₂-target is ≥ ε₀·(ω+1).
- **`third_source_gt`: every <₃-source a satisfies ε₀·(ω+1) < a.** Hence
  `rowTargets3_succ`: no <₃-target is ≤ ε₀·(ω+1)+1.
- `agreement_through_first_pair`: rows 0–2 agree with pure R₂ at every target ≤ ε₀·(ω+1)+1.
- `firstPair_witness_R3`, **`firstPair_eq_R3`**: the first <₂-pair of pure R₃ is
  ε₀·ω <₂ ε₀·(ω+1), with the same `firstSource`/`firstTarget` as pure R₂.
- `source_pureR2_profile`: a <₃-source at or below a row-3 target threshold is, in
  *canonical pure R₂*, a proper sup of its <₂-predecessors and a limit of such points.
- `third_source_ge_of_pureR2`: for every Y, if in pure R₂ every limit of proper sups of
  <₂-predecessors is ≥ Y, then **every** <₃-source is ≥ Y.

## 3. Status against the halting condition

Reached: a Lean-proved R₃ initial reduct (general form plus the unconditional numeric form at
ε₀·(ω+1)+1), and a proper lower bound for the first <₃-pair (source > ε₀·(ω+1), the R₂
first target).

The exact least pair is not reached. The blocking lemma is pure-R₂ only:

> **(B)** In `canon (· ≤ 2) false`, every limit of points that are proper suprema of
> their <₂-predecessors is ≥ υ_{ω²}. (The first rung is that every such point is ≥ υ_ω.)

With (B), `third_source_ge_of_pureR2` gives every <₃-source ≥ υ_{ω²} (Wilken L7).
Everything before (B) is proved. (B) needs pure R₂ beyond its core (υ₁ = 1^∞), and
the repo has no Lean description of R₂ past ε₀·(ω+1). The upper half (υ_{ω²} <₃ υ_{ω²+2})
also needs the Skolem-hull υ-terms and the R₂ base-transformation isomorphisms
(pp. 433–436). Neither exists in Lean. CONJECTURE (from the literature): both hold in
`presents (· ≤ 3) false`.

A candidate next step inside the repo (CONJECTURE, unproved): in pure R₂, a point
with cofinal <₂-predecessors is strictly above ε₀·(ω+1) + ε₀. This would use the
`RnSharpTargetBound` local-ε₀ tail law at the second pair, which is Astra's R₂ lane.
