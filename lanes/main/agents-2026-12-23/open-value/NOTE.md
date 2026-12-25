# open-value: are v and w known in the literature?

25 December 2026, Claude (Opus 5.6), subagent. Reading and conversion only: nothing about v or w was
computed or derived beyond one image taken from a published table (marked [hand]). Outside code was
read, not run.

## 1. Answer

**v is open. No source found asks for the least t, and none gives it.** New since the older notes:

1. Dougherty's 2^(2^2059) is **not** an expected value for v any more. He gave it as a possible value of
   j_(11)(γ_4), and Qi proved that j_(11)(γ_4) is far larger.
2. There is a **named upper bound**: v ≤ N, where γ_N = j_(13)(γ_16). One published word has the
   critical sequence γ_4 ↦ γ_256 ↦ γ_N. N itself is enormous (section 4).
3. A published lower bound holds for *every* such word: t > 2^2048. Ours, 2^(2^2059) (`four_far`), is larger.

So 2^(2^2059) ≤ v ≤ N. **w is not named anywhere**; only one word through N is (section 5).

## 2. The two normalizations

j is a rank-into-rank embedding (I3). γ_0 < γ_1 < … are the critical points of the algebra generated
by j; j_(1) = j, j_(n+1) = j_(n)(j); κ_0 = crit j, κ_(i+1) = j(κ_i). κ_0, κ_1, κ_2, κ_3 = γ_0, γ_1, γ_2, γ_4.
Qi writes κ_i^n for j_(n)(κ_i); the project of hzyhhzy writes J_n for j_(n).

Our number n is their γ_n, our word is their embedding, "first moves 4" is "critical point γ_4 = κ_3".
`Triple 4 256 t` is "critical sequence beginning γ_4 ↦ γ_256 ↦ γ_t" (with γ_256 = κ_2^7).
Their statements assume I3; ours are about finite tables. The transfer is the usual one, not checked here.

## 3. Dougherty [source]

*Critical points in an algebra of elementary embeddings, II*, arXiv math/9503204 (pages of the arXiv file).
- Section 8, p. 22, **Conjecture 8.1**: for all n, j_(2^f(n) − 3) has critical sequence beginning
  γ_0 ↦ γ_1 ↦ γ_f(n) ↦ γ_f(n+1), f(n) = 2^(2^C₂(n)); f = 2, 4, 256, 2^2048, 2^(2^2059), … Known for n = 0,
  proved there for n = 1. These words have critical point γ_0, not γ_4.
- p. 25: j_(13)(κ_3) = γ_256; and "It is possible that the irregular construction produces a very large
  initial segment of the list of critical points; if this is so, we would get equations like"
  j_(11)(γ_3) = γ_(2^(2^11)) and j_(11)(γ_4) = γ_(2^(2^2059)). A possibility, not a theorem.
- v is not among the values given or asked for. The link to v is ours: j_(12)(j_(12)) is a word
  4 ↦ 256 ↦ (index of j_(11)(γ_4)) (older note `fable52-mixed-minima`, U1).

*Critical points …* (I), arXiv math/9205202, Table 2, p. 20: critical sequences of j_(1) to j_(16).

## 4. Later work

**R. Qi, *Notes on Laver Tables***, arXiv 2501.06733v5 (3 July 2026) [source].
- Proposition 1.2 (1), p. 2: j_(11)(κ_3) ≥ γ_(2^(2^2059)), "Dougherty also conjectured that this is in fact
  an equality".
- **Proposition 1.3 (1)**, p. 2, proof in section 3: j_(11)(κ_3) ≥ γ_M with M = m_(ω+2)(2) in the
  Steinhaus–Moser hierarchy, which exceeds Graham's number. **So the second possible equation of
  Dougherty is false.** This is one value; it gives no lower bound for v.

**github.com/hzyhhzy/laver-table-results**, commit e293216 (22 December 2026). By its own README most
results were obtained by an AI system. No licence: cited, not copied. I ran nothing.
- `exact-values/j11-gamma3`: **j_(11)(γ_3) = γ_(2^2048)** under I3; paper proof, and a Lean theorem by their
  report. So the first possible equation of Dougherty is true.
- Same proof, Appendix B.2, (B2): if crit e = γ_4 and e(γ_4) ≥ γ_256, then e(γ_256) > γ_T, T = 2^2048.
  In our words: **every t with `Triple 4 256 t` is > 2^2048.** (Lean there: `full_small_critical_bound`.)
- `laver_table_lower_bounds/lower_endpoints/endpoints.md`, section 3: X = j_(13)(j_(14)) has the critical
  sequence **κ_3 ↦ γ_256 ↦ Σ, Σ = j_(13)(γ_16)**; and (4) there: Σ < j_(11)(κ_3). [paper proof]
  The sequence can be read off from Dougherty's Table 2: j_(14) has κ_1 ↦ κ_3 ↦ κ_2^13, and j_(13) sends κ_1
  to κ_3 and κ_3 to γ_256; κ_2^13 = γ_16 (II, p. 23). [hand, one line]
- Σ = γ_N with N > F_C(6), C the first ε-number above the limit of BMS. [paper proof; not checked]
- The words "least" or "minimal" are used there for other questions. Nothing on whether Σ is the least third point.

**Others.** arXiv 1810.00548 (Biane) and 2610.06106 (Aguilera–Iannella): no value of this kind. apgoucher/q5_bounds,
frenzymath/LaverTable, linenxi-ctrl/LaverResearch, jvanname/Laver-tables, Jhertel01/LaverTM62,
Rogerhu12/laver-reflection: text search only, no value found.
**Not opened:** the papers of Drápal (the search did not find their texts) and of Laver–Miller, and
Dehornoy's book. The hzyhhzy proof says that a third-level theorem of Drápal gives j_(11)(γ_3) directly.
An old value for a word with critical point γ_4 could still stand there.

## 5. What it settles

- **Place 6.** v stays open, between 2^(2^2059) and N. The word j_(12)(j_(12)), with third point j_(11)(κ_3), is
  not the best one: j_(13)(j_(14)) has a smaller third point. Whether some word is smaller still is not
  said anywhere. The phrase "Dougherty's expected value" for the lower bound must go.
- **Place 7.** w is defined through v, so it is open as well. Through N there is one named word: the same
  X continues N ↦ index of j_(13)(γ_256), since j_(14)(γ_16) = γ_256 (Table 2). [hand] This gives
  `Quad 4 256 N s` for one s; it is w only if N = v and s is least, and neither is known.
- The existence of a least chart: not touched.

## 6. A usable answer in the literature

An exact number is not needed. Enough for place 6 would be a name for v with a proof of leastness:
- "every embedding k with k: γ_4 ↦ γ_256 ↦ γ_t has t ≥ N" (then v = N, γ_N = j_(13)(γ_16)); or
- one embedding with a third point below Σ, named, with the same statement for it.
For place 7 the same for four points. For the question itself a comparison is enough: whether some
t > v allows a smaller next value than v does (`window`, `RoadMixedLeastSeven`).

## 7. Texts for the main thread

`OPEN-TARGETS.md`, section 6, place 6. Old: "The exact value is not known here; by our older notes it is
open in the literature (Dougherty, *Critical points in an algebra of elementary embeddings II*, section 8;
the paper was not opened again)". New: "The exact value is open; no source found asks for it (N:open-value).
Named upper bound: v ≤ N with γ_N = j₍₁₃₎(γ₁₆) (github.com/hzyhhzy/laver-table-results, commit e293216, under
I3). Dougherty's possible value 2^(2^2059) was for j₍₁₁₎(γ₄) and is refuted (Qi, arXiv 2501.06733v5, Prop. 1.3)".

`least-six/NOTE.md`, section 3, last bullet, and the receipt `fable52-mixed-minima`, U1, say "expected value";
a line that points here is enough. `mixed/EXPOSITION.md`, section 4: "exact critical points that are open"
stays right; the source should then be this note, since Dougherty does not ask for v.
