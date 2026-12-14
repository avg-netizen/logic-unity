# I1-RN-TOPPOINT (draft) — the top-point form of a level-2 bridge, decided at ε₀·ω

2026-12-14 · Claude subagent (lane: Qi ↔ R₂ top-point form), Candidate A. Follows
A-R1004 and `I1-RN-CORRESPONDENCE-draft.md`. Not filed. No existing file was edited.

Lean: `lean/LogicUnity/CrossRepo/RnTopPoint.lean` is a new file. `lake build
LogicUnity.CrossRepo.RnTopPoint` passed (3,376 jobs). `#print axioms` on every theorem
named below gives propext, Classical.choice and Quot.sound. There is no `sorry`,
`native_decide` or `admit`.

Grades: PROVED (Lean; literature facts entered as explicit hypotheses and named), EXECUTED,
CONJECTURE, LITERATURE (read), hand (an argument on paper only).

## 0. Verdict

There are two readings of the top-point form (§1).

* **Equational reading (TP-D): refuted at rank ε₀·ω.** Theorem D's top law says
  "top of a tree of rank ω^γ = ω^γ + top of its children forest". It predicts that the image
  of p_ep·N(3) has least top ε₀·(ω·2+1)+1. In pure R₂ the least top is
  ε₀·(ω²+ω+1)+1 (`theoremD_top_law_fails`, PROVED from named literature hypotheses).
* **Order reading (TP-ord): survives both targeted checks.** The least tops come in the same
  order as the Qi ranks (§2). The values fit Theorem D's law with the root exponent raised by
  one at γ = ε₀+1 (`A1_shifted_law`). At γ = ε₀ itself they fit the unshifted law
  (`K_unshifted`). TP-ord is neither refuted nor proved for a class. What remains is in §5.

The obstruction is one general law, `root_limit_of_pairs` (PROVED, any Rₙ with n ≥ 2, no
literature input). Suppose r ≤₁ t and a <₂-pair whose source is ≥ r lies below t. Then r
is a limit of <₂-pairs. Below ε₀·ω² no ordinal is such a limit. So a Qi root that
carries a unit child followed by a later child must sit at ε₀·ω² = ω^(ε₀+2), not at
ω^(ε₀+1).

## 1. The top-point form, stated

**Φ (forest semantics plus the dictionary).** Φ acts on unit forests (A-R09, LU-A-D7).

* Each node row becomes one point.
* Ancestry becomes ≤₁, exactly: ξ_a ≤₁ ξ_b iff a is an ancestor of b or equal to it.
  Non-ancestors are ≤₁-unrelated, so a new root or a later sibling sits above everything
  before it, unrelated to it.
* A unit at node y (a C row and its limit row) becomes one further point b with ξ_y <₂ b.

So p_ep = N(0) N(3) C(3,4) N(5) goes to K: r <₁ c <₂ b. It agrees with the conjectural
dictionary: one unit becomes one <₂-edge, and Σ₂ (rank ε₀) goes to the least pair below its
≤₁-root. del becomes "remove the top point" whenever the last row is a node row.

**TP-ord.** There is a strictly increasing h such that, for every P in the class, the
pointwise least exact realization of Φ(P) in R₂ has top point h(rank P).

**TP-D.** TP-ord, with h given by Theorem D's level-1 recursion:

* h(γ + ω^e) is h(γ) followed by the tree's own top, so h is additive over roots;
* the top of a tree of rank ω^e is ω^e + h(e).

At level 1 this is lh(ω^γ) = ω^γ + P(γ) (A-R03; `bridge_level1_semantic`).

## 2. The targeted checks

Ranks are Qi's (A-R09 table, PROVED there). Tops are least values over covers, with the
witnessing realization exact at the top.

| Qi pattern | rank | image | least realization | top | grade |
|---|---|---|---|---|---|
| p_ep | ε₀ | K | ε₀, ε₀·ω, ε₀·(ω+1) | ε₀·(ω+1) | PROVED `K_leastTop` |
| p_ep·N(0) | ε₀+1 | K0 = K + new root | …, ε₀·(ω+1)+1 | ε₀·(ω+1)+1 | PROVED `K0_leastTop`, `K0_exact` |
| p_ep·p_ep | ε₀·2 | K, then K again as a new root | second K at ε₀·(ω+2), ε₀·ω·2, ε₀·(ω·2+1) | ε₀·(ω·2+1) | hand + LITERATURE |
| p_ep·N(3) | ε₀·ω | A1 = K + new child of the root | ε₀·ω², ε₀·(ω²+ω), ε₀·(ω²+ω+1), ε₀·(ω²+ω+1)+1 | ε₀·(ω²+ω+1)+1 | PROVED `A1_leastTop`, `A1_exact` |
| children forest of p_ep·N(3) | ε₀+1 | F = pair + new root | ε₀·ω, ε₀·(ω+1), ε₀·(ω+1)+1 | ε₀·(ω+1)+1 | PROVED `F_leastTop` |

* **Order.** The ranks are ordered ε₀ < ε₀+1 < ε₀·2 < ε₀·ω, and the tops are ordered the same
  way (`tops_ordered` covers the three proved rows). TP-ord passes.
* **TP-D.** It predicts ω^(ε₀+1) + (ε₀·(ω+1)+1) = ε₀·(ω·2+1)+1 for A1, below the true top.
  TP-D is also not monotone in its own terms. Its additive clause gives ε₀·(ω·3+1) at rank
  ε₀·3, which is above its value ε₀·(ω·2+1)+1 at the larger rank ε₀·ω.
* **Shifted law.** ω^(ε₀+2) + leastTop F = leastTop A1 exactly (`A1_shifted_law`).
  At rank ε₀: ω^ε₀ + top(pair) = ε₀·(ω+1), so the law is unshifted there (`K_unshifted`).

**The first BO stage (rank S).** Not checked. The Wilken texts read here give no R₂
configuration for the small Veblen ordinal. Its μ-value would need Def. 3.6 of the 2021 paper,
with ι and χ evaluated at ϑ(Ω^ω). Also, Φ is not defined on the BO-stage pattern, which lies
in the DeepItems grammar and is not a unit forest. Halting condition: "if the texts give the
value". They do not.

## 3. Literature input (LITERATURE, read; entered in Lean as hypotheses)

* `LeastPair`: the pointwise least pair is ε₀·ω <₂ ε₀·(ω+1), so every pair has source ≥ ε₀·ω
  and target ≥ ε₀·(ω+1). Also ε₀ <₁ ε₀·ω ≤₁ ε₀·(ω+1). Source: Wilken 2012, Example after
  Prop. 7.4; 2021 §1 (l. 92–95, 1150–1152).
* `PairsBelow`: below ε₀·ω² the pairs are exactly the translates
  ε₀·ω·(k+1) <₂ ε₀·(ω·(k+1)+1). Basis (LITERATURE + hand):
  * R₂ copies [1, ε₀·(ω+1)] after each pair target (2021 l. 92–95, 1232–1235);
  * the ≤₁-minimal ordinals are κ_{ε₀+ξ} = ε₀·(ω+1)+κ_ξ, …, with κ_{ε₀·ω} = ε₀·ω²;
  * tc(ε₀·(ω+1)+1) = ((ε₀+1)) (2021 l. 3730).
* `PairsFrom` and the A1 witnesses:
  * every pair with source ≥ ε₀·ω² has target ≥ ε₀·ω²+ε₀·(ω+1);
  * ε₀·(ω²+ω) <₂ ε₀·(ω²+ω+1);
  * some r < ε₀·(ω²+ω) has r ≤₁ ε₀·(ω²+ω+1)+1.

  Source: Wilken 2021, Thm 4.2(a), "pred1(α) = o_{n−1,m_{n−1}}(α) if m_n = 1, n > 1",
  together with the worked example tc(ε₀·ω² + ε₀·(ω+1) + 1) = ((ε₀·ω),(ε₀+1)) (l. 3922). The
  proof of that case builds the translated copy of the interval (l. 3933). The evaluation
  o((ε₀·ω)) = ε₀·ω² is by hand; the Lean statement needs only some root below ε₀·(ω²+ω).

Lemma 7.2(2) of Wilken 2012 is **not** assumed. Its direction we use is proved, in a
generalized form, as `target_cap`.

## 4. General laws (PROVED; any Rₙ with n ≥ 2, pure or additive)

* `pair_cap_rel`: suppose a ≤₁ v, x < a, and a <₂-pair lies in (x, v). Then a <₂-pair lies
  in (x, a). This extends `pair_cap` with a parameter.
* `target_cap`: suppose β <₂ b, b ≤₁ v, b < v and δ < b. Then some y ∈ (δ, b) has β ≤₂ y.
  This is Wilken 2012 Lemma 7.2(2), with b+1 widened to any v > b.
* `root_limit_of_pairs`: the corollary stated in §0.
* `root_ge` and `A1_top_ge`: under `PairsBelow`, such a root is ≥ ε₀·ω². Under `PairsFrom`
  in addition, the top is ≥ ε₀·(ω²+ω+1)+1.

**A constraint on Φ for limit forests** (hand, from LITERATURE).

1. Suppose limit-row children (e.g. p_ep·N(6), rank ε_{ω^ω} < φ(2,0)) were read as
   ≤₁-children of the unit's target b.
2. The image would then contain c <₂ b <₁ t.
3. The least such c is φ(ω,0)·ω^ω (Wilken 2021 l. 1237), so the top exceeds φ(ω,0)·ω^ω.
4. That lies above the least top φ(2,0)·(ω²+2) of the image of Σ₃, which has rank φ(2,0)
   (2021 l. 1212).
5. This reverses the rank order.

So TP-ord needs limit forests placed elsewhere. `target_cap` explains why this happens: a
≤₁-successor of a target forces infinitely many <₂-successors of the source.

## 5. What remains (CONJECTURE)

* **Shifted Theorem D** on unit forests. The claimed law: the root of a tree of rank ω^e lies at
  ω^(ε₀+1+α) for e = ε₀+α with 0 < α, and at ε₀ for e = ε₀. So the exponent shifts by one for
  e ∈ (ε₀, ε₀+ω) and the shift is absorbed from ε₀+ω on.
  * Evidence: one exact instance (e = ε₀+1).
  * Heuristic: the root of the image of p_ep·N(3)ⁿ must be a limit of the roots for n−1,
    which gives ε₀·ω^(n+1).
  * Untested beyond that. Testing needs tracking-chain evaluation on [ε₀·ω², φ(2,0)·ω²].
* **The image of limit forests.** Fixing Φ on limit rows (§4 constraint) is the next
  definitional step. Without it TP-ord cannot be stated past p_ep·N(3)-type patterns.
* **Compatibility with E.** Not addressed. Level 1's P is not continuous either
  (P(ω) = ω+1), so continuity is not the right requirement.

## 6. Effect

* A-R1004's last surviving form splits in two:
  * the equational form is dead at ε₀·ω, for the same structural reason as the root form;
  * the order form is alive, with explicit values at the two targeted patterns.
* Components 3, 5, 6, 8 and 9 still get no transfer from R₂.
* The new laws `pair_cap_rel` and `target_cap` are general Rₙ facts that can be reused by any
  later level-2 attempt.
