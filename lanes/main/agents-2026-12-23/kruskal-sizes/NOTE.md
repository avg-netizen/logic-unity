# The sizes of the cases of Kruskal's theorem around the covering

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1650-claude-opus56-kruskal-sizes` · component 8, free target 7, not a blocked row. No safeguard stopped this work. Steps 1 and 2 of section 1 have since been proved in Lean (N:next-epsilon); the rest is not in Lean.

**Answer.** `ndSent` does not give `swSent`: ACA₀ does not derive ndSent ⟹ swSent [Lean + source, section 1]. With `gf_nd_iff_prv` (E, Lean) the lower end is closed and separate:

> ntSent ⟹ covcSent ⟹ swSent ⟹ gfSent ⟺ ndSent, and from `gfSent` or `ndSent` no way back to `swSent`, `foSent`, `covcSent`, `ntSent`.

So the covering of the canonical codes says more than their well-order, and the circle cannot be closed. In the upper part the sizes come out different, too, but there no arrow is shown to be irreversible.

## Missing, and weak points

1. **The upper part is not decided as derivations.** That swSent ⟹ covcSent and covcSent ⟹ ntSent cannot be derived is only expected from the sizes. Section 4 says what is missing.
2. **Sizes in the upper part are by hand,** some only as sketches (marked). They use Schmidt's lower bound for ordered trees with labels, which I know from memory and from its use in two papers.
3. Section 1 uses a theorem on ACA₀ whose proof I read, but not the works it cites, and Gödel's second theorem. That the first applies to these orders is by hand (N:next-epsilon, section 2).
4. **No case of Kruskal's theorem with exactly the size of the covering was found.** Restricting the second place of k to fewer symbols does not give one (section 5).
5. No second reader.

## 1. ndSent does not give swSent

Let N be the notations below ε_(κ+1), where κ is the type of the canonical codes: 0; an atom ε_u for each canonical code u, in the order of the codes; one more atom K above all of them; sums ω^x + r in normal form. Let N₀ be those without K.

**Step 1. RCA₀ derives: swSent ⟹ no sequence in N descends** [Lean: `sw_next_prv`; the law: `II_refl`]. Map I into the terms of `swSent`, with Q the map of `RoadWeakBaseWoKruskalMap`:

| 0 | ε_u | K | ω^x + r |
|---|---|---|---|
| c | h(c, Q u) | h(h(c,c), h(c,c)) | f(I x, I r, c) |

*If I a is embedded in I b, with exchange allowed in h, then a ≤ b.* Induction on b. h does not occur in Q u.
- b = 0: a = 0.
- b = ε_v: K does not go in, since h(c,c) is not in Q v. ε_u: Q u goes into Q v, so u ≤ v (`QQ_refl`); the exchange would need Q u in c. A sum f(I x, I r, c) would have to go into Q v, so it has no atom; then it is below ε₀ ≤ b.
- b = K: every element of N₀ is below K. A sum does not go in, since I K has no f.
- b = ω^y + s: a goes into I y or I s, and y, s ≤ b; or a = ω^x + r with x ≤ y and r ≤ s, so a ≤ b. ∎

*Test* (`nexteps.py`): 42,324 embedded pairs, none false; the control with K ↦ h(c,c) gives 1,603 false ones. (Without the mark h(c,·) on the atoms no false pair was found; the symbol h is needed for K.)

**Step 2.** T := ACA₀ + "N₀ is a well-order". T derives `ndSent`, by u ↦ ε_u [Lean: `nzer_nd_prv`].

**Step 3** [source: J. Walsh, *Reflection ranks via infinitary derivations*, arXiv 2107.03521, Theorem 3.1, read with its proof]. ACA₀ + WO(ε_α) proves, for every γ < α, that ACA₀ + WO(ε_γ) is Π¹₁-sound. His α is a point of an order and stands for what is below it. Take the order of the codes with K and one more point K′ on top, α = K′ and γ = K: then ε_α is N and ε_γ is N₀. He asks that EA proves the order linear; a copy of the order meets this (N:next-epsilon, section 2). So ACA₀ + "N is a well-order" proves the consistency of T.

**End** [Lean up to the two quoted theorems: `next_of_arrow`, `sep_of`]**.** If ACA₀ derived ndSent ⟹ swSent, then T would derive that N is a well-order, and so its own consistency. T holds in the standard model, so it is consistent, against Gödel's second theorem. The same holds with `gfSent` for `ndSent` (`gf_nd_iff_prv`), and with `foSent`, `covcSent`, `ntSent` for `swSent`, since each of them implies it. RCA₀ is weaker, so it does not derive these arrows either. ∎

*In E's proof* the place where h stops the argument: the value of a name needs "if a box with three free places is there, then no box with two or one". With h the first name has both.

## 2. The five sizes

o is the largest order type of a linear extension. φ with three or four places as in Schütte; ϑ as in the papers. The translation ϑ(Ω³+Ω²β₂+Ωβ₁) = φ(1,β₂,β₁,0) is from memory, for the values used here.

| Sentence | o | Grade |
|---|---|---|
| `ndSent` (type of the codes) | ϑ(Ω³+Ω) = φ(1,0,1,0) | [Lean `qi_type`]; notation by hand |
| `gfSent` | the same | ≤ [source 1]; ≥ by the map Q [Lean `QQ_refl`] |
| `swSent`, `foSent` | ϑ(Ω³+Ω²+Ω) = φ(1,1,1,0), the same for both | ≤ [source 1]; ≥ [hand, section 3, with source 2] |
| `covcSent` | from φ(1,1,λ,0) to φ(1,1,λ·ω+1,0), λ = φ(ω,0) | ≥ and ≤ [hand, section 3, λ as a sketch] |
| `ntSent` | φ(1,1,Γ₀+1,0) | [hand, sketch; ≤ with source 1] |

- *Source 1:* Van der Meeren, Rathjen, Weiermann, *Well-partial-orderings and the big Veblen number*, Theorem 6 (read): o(T(W)) ≤ ϑ(o(W(Ω))) for sums of products Xˡ × Y. The equality is their "general conjecture … with the exclusion of some obvious exceptions"; the paper does not prove it for our W.
- *Source 2* [from memory; used in this form by Buriola and Weiermann, arXiv 2511.11196, proof of Theorem 3.1, read]: Schmidt's lower bound for ordered trees with labels. I use it for one symbol f with three places, one-place symbols with labels from E and constants from B: o ≥ ϑ(Ω³ + Ω·o(E) + o(B)).
- One obvious exception matters below: for c and one symbol with two places o = ε₀, not ϑ(Ω²) [de Jongh; from memory].

## 3. Where the numbers come from

**swSent: the exchange costs nothing.** An exchangeable pair h(b,x) works as a one-place symbol with label b if x contains a mark that no label contains; then the two places cannot be confused.
- Take terms m and t₀ = h(m,m), and B = the terms in which m is not embedded. Send a constant b to h(m, h(b,t₀)), a one-place symbol with label b to h(b,·), and f to f. No false embedding [hand; `lower.py`: 18,811 embedded pairs, 0 false; 1,004 false if labels may contain the mark].
- So the terms with f and h have size at least φ(1,0,β,0) for all β below that size, hence at least φ(1,1,0,0). With B in g(h(b,t₀)) as constants beside f and h, g closes this off once more: φ(1,1,1,0).
- Upper bound: the ordered embedding is contained in the one with exchange.

**Exponents: λ = φ(ω,0).** The trees of the exponents ω^a in canonical codes are binary trees: a = P + ω^b has the tree of P and that of b. But the place of P carries a tail whose length is the right depth of b. In words: (P,b) goes into (P′,b′) at the root iff b goes into b′ and (P with its tail) goes into (P′ with its tail) or into a node inside P′. This rule agrees with the trees on all pairs of 712 exponents (30,995 embedded, 0 differences; `labels.py`).
- *Lower* [hand, sketch]. p(x,y) = ω^(x+1) + ω^(y+1), sorted, is an exchangeable pair. v_m(x) = ω^(x+1) + (a tower of m letters ω), m ≥ 2, are one-place symbols with v_m ≤ v_(m+1), and v_m does not go into p, because of the tail. Tests: about 114,000 embedded pairs, 0 false; controls false. A pair and N such symbols give φ(N,0), up to small shifts.
- *Upper* [hand, sketch]. Consider trees whose nodes (P,b) are free if b has right depth below m, and else have P in a set A. Terms that avoid (t₁,t₂): either they contain a node over t₁ with a tail at least as long as that of t₂, and then everything above it is a word with labels that avoid t₂; or they do not, and then they are free only up to a smaller m, or A gets smaller. This gives φ(m,·) by induction, and λ ≤ φ(ω,0). What is used later is only λ < Γ₀.

**covcSent.** *Lower:* the terms of `swSent` with one-place symbols k_a, a below ε₀, sent to the sum with one term of exponent ω^(ω^(a+1)). All these exponents have tails of one length, so labels are compared exactly. Tests: all 652 terms canonical, 16,118 embedded pairs, 0 false. *Upper:* labels are pairs of an exponent tree and its tail, so at most λ·ω, and g is one label more; then source 1.
Already two labels give more than φ(1,1,1,0), so covcSent is larger than swSent whatever λ is.

**ntSent.** The second place of k holds any term over c, h, k. These have size Γ₀: one of the two symbols, with a bounded place, gives one-place symbols beside the other, so φ(β,0) for all β below the size. In canonical codes the exponents are sorted and carry tails, and this is lost.

## 4. What is missing for the upper arrows

To show that swSent does not give covcSent, two things on top of section 1:
1. *From a well-order to swSent:* E's map for names with a box h[free, free]. For `foSent` is enough, since it implies `swSent`. The values must be notations up to φ(1,1,1,0); the canonical codes end at φ(1,0,1,0).
2. *From the covering to the next epsilon number:* a map like I from notations up to φ(1,1,1,0) into canonical codes. My lower bounds speak of order types and give no such map.

With 1 and a map from the same notations into the terms of `swSent`, RCA₀ would also derive swSent ⟺ foSent. For covcSent against ntSent the same two things are needed one level higher, and first a full proof of λ < Γ₀.

*For E:* nothing further is needed for `gfSent`. For `ntSent` or `covcSent` the way back from `ndSent` is excluded by section 1; the map would need larger notations than the canonical codes.

## 5. Which case has exactly the size of the covering?

- `swSent` and `foSent` are too small. `ntSent` is too large, if the sketch for λ holds.
- Restrict the second place of k to terms over some of the symbols c, g′ (one place), h: the labels then have sizes ω^(ω^n), ε₀ or φ(n,0). The covering needs at least φ(ω,0), the supremum of these. So no such class with finitely many symbols has the right size; an infinite list of one-place symbols g₁ ≤ g₂ ≤ … would.
- My advice: as an exact case take the well-order itself, once 1 and 2 of section 4 exist for it. A case of Kruskal's theorem with finitely many symbols is not to be expected.
- By size nothing prevents covcSent ⟹ foSent (open in N:kruskal-swap).

## 6. Suggested texts

Only for section 1, and only if the main thread wants a statement of this kind on the page; it is [hand + source].

**ROADMAP.md.** Old: `for the canonical codes alone the exact case is open, between `ntSent` and `swSent` (`covc_sw_between`, no second reader yet) |`
New: `for the canonical codes alone the exact case is open, between `ntSent` and `swSent` (`covc_sw_between`, no second reader yet); it is not `gfSent`: ACA₀ does not derive gfSent ⟹ swSent [hand, with a theorem of Walsh; N:kruskal-sizes] |`

## Files

`scratch/nexteps.py`, `labels.py`, `lower.py` with their logs; they use `paper-read/scratch/defs.py` and `wo-kruskal/scratch/qmap2.py`.
