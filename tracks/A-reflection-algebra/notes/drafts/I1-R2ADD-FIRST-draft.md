# I1-R2ADD-FIRST (draft) — The least additive <₂-pair is (1_ω, 1_{ω+1}), using Wilken's base change

2026-12-15 · II-6 · Claude lane `R2AddFirst*` · Lean file
[R2AddFirstPeriodic.lean](../../../../lean/LogicUnity/CrossRepo/R2AddFirstPeriodic.lean)

Notation: Q = `canon (· ≤ 1) true` (additive R₁⁺); J = `allEpsLevels Q` = {x | x <₁ ∞};
e = enumOrd J; μ = e(0); λ = e(ω) = `firstIncomingLimit`; (a,b) is the least proper row-two
pair of any `presents (· ≤ 2) true R`.

## What was already known (do not redo)

The landmarks (1) and (2) of this lane were already established in Dec-11 work, mostly Lean:
row-one agreement through b (`additive_agreement_to_target`, A-R226), λ ≤ a < b <
additiveOrderTwoReach (A-R226), b is the next J-point after a (A-R235), and
a = λ ⟺ `GlobalExtensionTest λ e(ω+1)` (A-R232). A-R238–245 verified the test for first
tuples up to Z_ω(λ) and reduced the full test to a "rigid step" across finite levels. The
open question was whether a = λ.

## Results

**PROVED (Lean), bundling.** `additive_first_landmarks` packages the additive initial
reduct and the unconditional bounds above in one statement.

**PROVED (Lean), new.** `BaseChange p D π` says the following. π fixes [0,p). It maps D into
[0,p⁺), where p⁺ is the next J-point after p. Its image covers [0,p⁺). It preserves every
signed additive one-row matrix on samples from D. `BaseChanges x y` asks for such a map from
a domain containing any given finite tuple below y, at some p ∈ J with p < x and p above any
given finite parameter list.

* `test_of_baseChanges`: for x ∈ J, `BaseChanges x y ⇒ GlobalExtensionTest x y`. The copy
  is π(w). A challenge u is first pushed below a finite level point over p by the proved
  `level_reply` (A-R245). It is then pulled back through π.
* `rewitness_next_of_baseChanges`: `BaseChanges x x⁺ ⇒ Rewitness₂ Q 1 true x x⁺`. This is the
  ordinary-language <₂ test from x to its J-successor. It is the additive analogue of the
  pure law ε₀·ξ <₂ ε₀·(ξ+1) for limit ξ.
* `first_pair_of_baseChanges`: `BaseChanges λ e(ω+1) ⇒ a = e(ω) ∧ b = e(ω+1)`.
* `baseChange_id`: the identity on [0,p⁺) is a `BaseChange`, so the structure is not vacuous.
  All the content sits in requiring that D contain the tuple from [x,y).

All five theorems use only `propext, Classical.choice, Quot.sound`. There is no `sorry` and no
`native_decide`. Only my own module was built.

**LITERATURE + hand check: `BaseChanges λ e(ω+1)` holds.** Wilken 2007a (*Ordinal
arithmetic based on Skolem hulling*) gives two ingredients. Def. 5.1 defines
π_{σ,τ} : T^τ[σ] → T^σ for σ ∈ {1} ∪ (E ∩ τ). Lemma 5.3 shows that π is a (<,+)-isomorphism
onto T^σ that fixes ordinals below σ, and that T^τ[σ] ∩ τ = σ. Wilken 2007b (*Σ₁-elementarity
and Skolem hull operators*) gives two more. Cor. 5.7 is dynamic periodicity: on
T^τ[σ] ∩ (τ,Ω₁), π preserves <₁ and lh(π α) = π(lh α). Cor. 5.10 says T^τ ∩ Ω₁ =
min{α > τ | α <₁ ∞} and {α | α <₁ ∞} = {1_ρ}. So J = {1_ρ}, λ = 1_ω, e(ω+1) = θ^λ = T^λ ∩ Ω₁.

The hand check goes as follows. Take parameters below λ and w below θ^λ. Each w_j is in T^λ
with finitely many parameters. Pick p = e(N) above all of them. Every J-point is epsilon, so
p ∈ E. Put D = T^λ[p] ∩ Ω₁ and π = π_{p,λ}. Then:
* **fix** holds because T^λ[p] ∩ λ = p.
* **into** and **onto** hold because T^p ∩ Ω₁ = θ^p = p⁺ = ⨆ₖ nextEpsLevel p k
  (`next_intersection_iSup`).
* **Order, equality and addition** are preserved by Lemma 5.3.
* **Row one, both directions:**
  * For α,β > λ: lh is preserved and ≤₁-reach is the interval [α, lh α].
  * For λ itself: π(λ) = p, and both points are in J.
  * Mixed pairs d < p ≤ d′: d ≤₁ d′ ⟺ d ≤₁ λ ⟺ d ∈ J ⟺ d ≤₁ π(d′), since λ and p are
    both in J and π(d′) ≥ p.

Two independent consistency checks support this:
1. The pure case. Carlson's rigid periodicity gives exactly ε₀·ω = e_pure(ω).
2. The Dec-11 Lean results A-R238/242/243. They verify the test at λ by explicit atom
   substitution λ ↦ p for every first tuple below Z_ω(λ), which is the base change restricted
   to that band. A-R244's e(ω+1) = supₙ mₙ(λ) matches θ^λ.

**Conclusion (LITERATURE-conditional, Lean-reduced).** The least proper additive <₂-pair is
(e(ω), e(ω+1)) = (1_ω, 1_{ω+1}). This answers the CONJECTURES.md question "Is a = λ?"
positively, modulo Wilken 2007 Cor. 5.7/5.10 and Lemma 5.3. It also puts λ in the signed II-6
core (`limit_witness_iff_first_source`).

## Caveats / what is not done

* The Lean result is conditional. `BaseChanges` is a hypothesis, and formalizing Wilken's
  T^τ and ϑ^τ is out of scope. If Cor. 5.7 had a slip, the reduction still stands, but the
  value would revert to "open, λ ≤ a".
* I read the claim π_{p,λ}(λ) = p off Lemma 5.3. It is forced, because π is an order
  isomorphism onto T^p, T^p ⊇ [0,θ^p), and T^λ[p] ∩ λ = p. I did not find it as a printed
  clause.
* `rewitness_next_of_baseChanges` is a statement in the ordinary language. It says nothing
  about R's own <₂ above b, where R₁ and Q₁ may differ.
* Item (3) of the brief (κ-index or hard walls): RnHardWall and RnRow1Exactness are already
  stated for any `additive`. The new transferred law is the limit-point <₂ law above, which
  holds conditional on base change.
