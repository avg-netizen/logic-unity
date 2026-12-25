# From the covering to the notations of M_ℓ, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `cover-lower` · component 8, free target 7, not a blocked row. The proof followed is `../cover-order/PROOF.md`, sections 5 and 6 (the lower side).

Goal: RCA₀ ⊢ covcSent ⟹ no sequence in M_ℓ descends.

## Missing

- (a) Lemmas 7 and 8: the labels for the expressions below ℓ.
- (d) The system M_ℓ, the map I with the case of stage 2, Lemma 10, and the sentence over RCA₀.

## Done

| Step of PROOF.md | Lean | State |
|---|---|---|
| (b) the word of an exponent and its tree, **for all exponents given as binary trees** | `RoadWeakBaseCovLowWord`: `rdg_lab`, `rdg_top` | checked directly; official build waits in the queue |
| (c) the source of κ_b(x), its tree, canonicity, **Lemma 9** | `RoadWeakBaseCovLowSrc`: `ts_kap`, `Jk_can`, `Zk_refl` | the same |
| the end of section 6 for terms: covering ⟹ a good pair for terms over c, g, h, f and all κ_b | `covc_good_fk` | the same |

Nothing in the paper proof had to be changed for (b) and (c).

## Choices to know when going on

- A label is the tree of ω^(P+ω^b) itself: `L0` = a₁, `Kl P b` = b₁(P, a₁, a₀) if b = 0, else b₁(b₀(P, `tb` b, a₀), b, a₀). So the order E of the paper is `Emb` on labels, and no translation is needed.
- `ww b` is a word defined by recursion on the label; its reading needs no condition. Only `Gl b` (value in normal form, `pwW` of the value = `ww b`) needs the order of the terms.
- The term κ_b(x) is `kk b x` = b₁(b, x, c), with the label in the first place. In `Fk` the labels satisfy `Fb`: `Gl`, and tail `tw` (right depth 2).
