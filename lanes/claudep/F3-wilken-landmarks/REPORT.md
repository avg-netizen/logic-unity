# F3 — pure-R₂ landmarks against Wilken 2021: REPORT

2026-12-15 · Fable 5.2 via claudep, round F3.

**Outcome.** Target 1 is proved in Lean. **Target 2 (σ ≤ ε_ω) is halted as a disagreement**: it is
not Lean against a printed Wilken value, it is the brief's target against (a new Lean
characterization of B(n)) + (Wilken's printed values). Targets 3 and 4 were not attempted
(3 depends on 2). No existing file was edited.

Grades: **[Lean]** compiled here, no `sorry`/`native_decide`, axioms `propext, Classical.choice,
Quot.sound`; **[paper]** read off Wilken 2021 as quoted in `I1-WILKEN-LANDMARKS-draft.md` (I did not
reopen the PDF; one OCR line was grepped to see the p. 20 context); **[hand]** my own recomputation
from Wilken's definitions, one route only; **[conj.]** not established.

## 1. Files and build

| file | lines | build |
|---|---|---|
| `lean/LogicUnity/CrossRepo/RnWilkenLandmarks.lean` | 98 | `lake build LogicUnity.CrossRepo.RnWilkenLandmarks` — ok (3675 jobs) |
| `lean/LogicUnity/CrossRepo/RnWilkenLandmarksSibling.lean` | 176 | `lake build LogicUnity.CrossRepo.RnWilkenLandmarksSibling` — ok (3674 jobs) |

Both rebuilt together once more at the end (3682 jobs, ok). 13 `#print axioms` lines, all
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `native_decide` or `axiom` in either file.

## 2. Target 1 — lh(ε₀) = ε₀·(ω+1) — DONE [Lean]

Namespace `LogicUnity.CrossRepo.RnWilkenLandmarks`; all for every `hR : presents (· ≤ 2) false rows`.

```lean
theorem eps_min1 (hR) : Min1 (rows 1) (ε₀ : Ord)
theorem eps_isLh (hR) : IsLh (rows 1) (ε₀ : Ord) (ε₀ * (ω + 1))
theorem rows1_eps_iff (hR) (y : Ord) : rows 1 ε₀ y ↔ ε₀ ≤ y ∧ y ≤ ε₀ * (ω + 1)
theorem root_eps_mul (hR) : root (rows 1) ((ε₀ : Ord) * (ω + 1)) = ε₀
theorem eps_isKappaIndex (hR) : IsKappaIndex (rows 1) (ε₀ : Ord) ε₀        -- κ_{ε₀} = ε₀
theorem not_hardWall_eps (hR) : ¬ HardWall rows (ε₀ : Ord)
theorem eps_next_value :
    IsLeast {w : Ord | w ∈ canonicalRange 2 ∧ (ε₀ : Ord) < w} ((ε₀ : Ord) * (ω + 1))
```

Proof route: `agree_P` (row one = pure R₁ at targets ≤ P) with `epsilon_reaches` gives ε₀ ≤₁ P;
P is a canonical value, hence a hard wall, so nothing from ε₀ goes past it;
`no_pureR1_predecessor_epsilon` gives minimality; `valueIndex_P` (ι(T₁) = ε₀) with
`isKappaIndex_valueIndex` gives κ_{ε₀} = ε₀.

Agrees with the draft's derived value (§1f, "lh(ε₀) in R₂ = ε₀·(ω+1)") and with Wilken's printed
lh(ε₀·(ω+1)) = ε₀·(ω+1) (p. 2). No disagreement.

## 3. Target 2 — σ ≤ ε_ω — HALTED: disagreement

### 3a. New Lean: what B(n) and σ measure

Namespace `LogicUnity.CrossRepo.RnWilkenLandmarksSibling`; `B n = RnLimitRowCode.value n`,
σ = `iterationSup`. The sibling code is r, c, b, x₁…xₙ with r ≤₁ all, c ≤₁ all above it, c <₂ b.

```lean
theorem cov_of_pair_reaching (hR) {r c b : Ord} (hrc : r < c) (hcb : c < b) (n : ℕ)
    (hr : rows 1 r (b + n)) (hc : rows 1 c (b + n)) (hpair : rows 2 c b) :
    Cov rows (diagram n) (spanLabels r c b n)
theorem value_le_of_pair (hR) … : B n ≤ b + n
def PairReach (rows) (n) (v : Ord) : Prop :=
  ∃ r c b, r < c ∧ c < b ∧ rows 1 r (b + n) ∧ rows 1 c (b + n) ∧ rows 2 c b ∧ v = b + n
theorem value_isLeast (hR) (n) : IsLeast {v | PairReach rows n v} (B n)
theorem value_pair_lh (hR) (n) :
    ∃ ρ c b, Min1 (rows 1) ρ ∧ ρ < c ∧ c < b ∧ rows 2 c b ∧
      IsLh (rows 1) ρ (b + n) ∧ IsLh (rows 1) c (b + n) ∧ B n = b + n
theorem value_succ_is_succ (hR) (n) : ∃ x, B (n + 1) = x + 1
theorem iterationSup_le_iff (hR) (E : Ord) :
    iterationSup ≤ E ↔ ∀ n : ℕ, ∃ r c b, r < c ∧ c < b ∧ rows 1 r (b + n) ∧
      rows 1 c (b + n) ∧ rows 2 c b ∧ b + n < E
theorem value_le_of_epsilon_reach (hR) {E : Ord} (hE : 0 < E) (n : ℕ)
    (h1 : rows 1 E (E * (ω + 1) + n)) (h2 : rows 2 (E * ω) (E * (ω + 1)))
    (h3 : rows 1 (E * ω) (E * (ω + 1) + n)) : B n ≤ E * (ω + 1) + n
```

In words [Lean]: **B(n) is the least lh(c) of a <₂-source c that reaches exactly n points past
its <₂-target b** (lh(c) = b + n, and b + n = lh(ρ) for a ≤₁-minimal ρ < c). For n ≥ 1, B(n) is
a successor ordinal. And **σ ≤ E holds iff for every n there is a pair c <₂ b with c ≤₁ b + n
and b + n < E.**

### 3b. The two sides

**Side A (brief; I1-FRONTIER conj.; steering).** σ = ε_ω, "the B(n) roots/values below it",
ι(B j) = ε_j, ν = ε_ω·(ω+1)+1. By `iterationSup_le_iff` [Lean] this needs, for every n, a <₂-pair
c <₂ b **below ε_ω** with lh(c) ≥ b + n.

**Side B (Wilken, as quoted in the draft).**
- p. 16 [paper]: "λ_{ε₀} = ε₀, λ_{ε₁} = ε₁, while λ_{ε_ω} = ε_ω + 1 and λ_{ε_{ω²}} = ε_{ω²} + 2".
- p. 20 [paper]: "While we still have μ_{ε_ω} = ω (but lh(ε_ω) = ε_ω·(ω+1)+1), …"
- p. 61 + Thm 4.2a [paper]: tc(ε_ω·(ω+1)+1) = ((ε_ω, ω), (ε_ω+1)), so pred₁ = ε_ω·ω.
- draft §9 [paper, with the draft's own caveat on Def 3.59]: Succ₂(ε_ω·ω) = {ε_ω·ω, ε_ω·(ω+1)}.

These three relations are exactly the hypotheses of `value_le_of_epsilon_reach` at E = ε_ω, n = 1.
So Wilken's printed pair (ε_ω·ω, ε_ω·(ω+1)) is a B(1)-configuration **sitting at ε_ω, not below
it**, and it is the first place the paper shows a <₂-source reaching past its target: for ε₀ and
ε₁ the printed λ = τ gives lh(τ) = τ·(ω+1) = the top <₂-successor of τ·ω (ε₀: [Lean], §2;
ε₁: [hand], Def 3.43(6) with λ_{ε₁} = ε₁, one route).

Consequences:
1. If the pair at ε_ω is the least one with lh(c) > b, then **B(1) = ε_ω·(ω+1)+1 > ε_ω, so
   σ > ε_ω and target 2 is false as stated.** The "if" is [conj.]: it rests on Wilken's
   classification (Cor 4.6), which I did not check over all tracking-chain shapes. Supporting
   sketch [hand]: c <₂ b with c ≤₁ b+1 forces <₂-pairs nested to every finite depth below c
   (reflect {c, b}, lift by Σ₂, repeat); a pair of size τ̃ holds a depth-k nest only if
   τ̃ ≥ ε_{k−1}, so c ≥ sup ε_k = ε_ω.
2. ι(B j) = ε_j fails for j ≥ 1 on Wilken's formulas: it would make B(j) = lh(ε_j) = ε_j·(ω+1)
   [hand], a limit ordinal, while B(j) is a successor [Lean, `value_succ_is_succ`].
3. The pattern that does fit [conj.]: ζ_τ = n first occurs at τ = ε_{ω^n}, and
   lh(ε_{ω^n}) = ε_{ω^n}·(ω+1)+n (n = 1 printed, p. 20; n = 2 [hand] from the printed
   λ_{ε_{ω²}} = ε_{ω²}+2). That gives
   **B(n) = ε_{ω^n}·(ω+1)+n (n ≥ 1), ι(B n) = ε_{ω^n}, σ = ε_{ω^ω},
   ν = lh(ε_{ω^ω}) = ε_{ω^ω}·(ω+1)+ω+1** [hand, one route], and this ν would equal V(S_ω)
   (S_ω needs c <₂ b, c ≤₁ x <₁ y, i.e. reach b+ω+1) — Lean currently has ν ≤ V(S_ω).

Checks of reading B against existing Lean (all consistent, none decisive): B(0) = ε₀·(ω+1)
(`RnFirstPairIntegration`), ε₀·ω^(ω²) < B(1), B(k)·ω ≤ B(k+1), σ additively closed and closed under
·ω, σ ≤₁ σ+1 and σ+2, σ+1 < ν ≤ V(S_ω) < V(Q₂). Reading A is also consistent with these; nothing
in Lean separates the two yet.

**Not claimed:** that Wilken has a slip. Every printed value used here is consistent with reading
B. The conflict is between the brief's σ = ε_ω and the paper, mediated by `value_isLeast`.

## 4. Targets 3 and 4 — not attempted

Target 3 (ν = ε_ω·(ω+1)+1) presupposes σ = ε_ω. If reading B holds, ε_ω·(ω+1)+1 is B(1), not ν.
Target 4 not reached. V(Q₂) = φ(2,0)·(ω²+2) is untouched by the above.

## 5. Failures, limits, housekeeping

- No Lean statement here evaluates B(n) for n ≥ 1 or bounds σ against any ε-number; the lower
  bound B(1) ≥ ε_ω needs R₂ computed up to ε_ω, which the tree does not have (current reach is
  about ε₀·ω^(ω²+ω)).
- [hand] values (lh(ε₁), lh(ε_{ω²}), lh(ε_{ω^ω})) are single-route; by the user's rule they are
  not yet Lean targets.
- Two compound shell commands were refused by the permission mode; redone with the search tools.
  Nothing deleted, nothing committed, no network use, no unwanted files.

## 6. Single next step

Have the PDF checker settle one question from Cor 4.6 a)/b): **is (ε_ω·ω, ε_ω·(ω+1)) the least
<₂-pair c <₂ b with lh(c) > b** (and corroborate lh(ε₁) = ε₁·(ω+1) by a second route)? If yes,
retarget to B(1) = ε_ω·(ω+1)+1, σ = ε_{ω^ω}, ν = V(S_ω); the abstract Lean test of the last is
`rows 1 σ V(S_ω)` (root of V(S_ω) is σ), which needs no ordinal arithmetic.
