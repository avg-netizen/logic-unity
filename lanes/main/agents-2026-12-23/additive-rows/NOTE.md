# additive-rows (lane B, 25 December 2026)

Question: Wilken's claim on R₂ with addition, the compensation conjecture for n = 2, and our cited bound for three rows. Can all three be right?

Grades as in `patterns-text/TEXT.md`; [reading] = our comparison of texts.

## 1. Sources

**Order, core, addition.** The words mean the same in all places, and the same as with us.

- *Order n*: the relations are ≤₁, …, ≤ₙ, and α ≤ₖ β means that (α; …, ≤₁, …, ≤ₙ) is a Σₖ-elementary substructure of (β; …). [source: Carlson–Wilken 2012, Def. 1.1; Carlson 2009, introduction]
- *With addition*: 0 and + are in the language, and + is the graph of addition restricted to the segment: "interpret + by the graph of ordinal addition rather than the function" [source: Carlson 2009, introduction]; "+ is interpreted as the graph of ordinal addition restricted to the respective universe" [source: Wilken 2007, Σ₁-elementarity and Skolem hull operators]. Carlson's R₂ of 2009 is Wilken's R₂⁺.
- *Core*: the ordinals that occur in an isominimal finite substructure, that is, one that is pointwise minimal among its isomorphic copies. For a finite closed substructure of R₂⁺ there is exactly one isominimal copy [source: Carlson 2009, introduction].
- For order 3 and more Carlson speaks of a variant of the relations; there only order types are compared.

**The three statements.**

1. Compensation. "In the case of patterns of order 1 the increased strength resulting from basic arithmetic functions such as addition, is matched by pure patterns of order 2 … According to a conjecture by Carlson, this phenomenon of compensation holds generally for all orders." [source: Wilken 2021, introduction]
2. Wilken's claim. "We claim, as in [61], that the segment of countable ordinals denoted by the Skolem-hull notation system derived from the first ω-many weakly inaccessible cardinals covers (the domain of) Core(R₂⁺)." "The analysis of R₂⁺ is a topic of future work." [source: Wilken 2021] In 2018: "A subject of ongoing work is to verify our claim that the core of R₂⁺ matches the proof-theoretic strength of a limit of KPI-models". His slides of 2015 say less: "It is conjectured that Core(R₂⁺) reaches beyond |KPI| and that Core(R₃) has the same order type (future work)." [source]
3. Our bound. The three-row matrices have order type ≤ κ₃ [Lean], and their order type is at least |Π¹₂-CA₀| [outside, reading].

**Sizes.** These replace two grades [memory].

- "At this point the reader might ask whether the theories with Πₙ-reflection carry us anywhere near the level of Π¹₂-comprehension. The answer is, unfortunately, 'no' by a wide margin." [source: Stanford Encyclopedia, Proof Theory, appendix D.2] Also there: "The strength of (Π¹₂-CA) dwarfs that of (Δ¹₂-CA)+BI", and KPi, with one inaccessible cardinal in its notations, proves the same sentences of second order arithmetic as (Δ¹₂-CA)+BI.
- These sentences do not mention the restricted induction of Π¹₂-CA₀. For that: Σ¹₂-comprehension without parameters plus Π¹₁-CA₀ has the same ordinal as KPℓʳ + (M ≺_Σ₁ V), and there "M is a model of KPω and the axiom (Lim), i.e., a model of KPi" [source: Arai 2022, An ordinal analysis of a single stable ordinal, introduction and Theorem 1.5]. That theory of second order arithmetic is part of Π¹₂-CA₀ [reading].
- L_κ ≺₁ L_{κ+1} holds exactly if κ is Πₙ-reflecting for all n [source: the same appendix, Lemma D.6]. So a stable M as above is Πₙ-reflecting for all n and is a limit of recursively inaccessible ordinals [hand]. That covers ω of them, which is what a notation system from ω weakly inaccessible cardinals needs [reading; Wilken makes the same comparison for one].

**Result of stage 1.** The conflict does not disappear on reading. Statement 2, statement 1 for n = 2 and statement 3 cannot all be right, if the readings hold.

Two further points:

- Carlson 2001 (section 13) expects that the core of R_ω gives the ordinal of second order number theory. Our bounds for all N agree with this. Wilken's sentence that Rₙ-patterns "just suffice" for Πₘ-reflection does not [reading].
- Statement 1 plays no part if R₂⁺ itself reaches the three-row matrices. That is stage 2.

## 2. The map

Write R_n⁺ for R_n with addition (n = 1, 2). Let y > 0 be an ordinal, y = δ + s, where s is the last term of its normal form: s is additively indecomposable and all terms of δ are ≥ s. Put last(y) = s. Rows are counted from 1. For y < y′ define

- **y ⊲₁ y′**: y′ = δ + v with s <₁ v (v is unique);
- **y ⊲₂ y′**: y ⊲₁ y′ and last(y) < last(y′);
- **y ⊲₃ y′** (only for n = 2): y ⊲₁ y′ and last(y) <₂ last(y′).

So ⊲₃ ⊆ ⊲₂ ⊆ ⊲₁. The new row is the second one, and it comes from addition: the last term grows. The relation <₂ moves to row 3 and is asked only between last terms. This matters, since a <₂ b makes b a limit of indecomposables; asked between the points themselves, it would leave no room for sums.

A *realization* of a matrix with n+1 rows is a strictly increasing map from its columns to ordinals > 0 such that i a k-ancestor of j gives f(i) ⊲ₖ f(j). For a nonempty matrix A let v(A) be the least possible value of the last column.

> **Theorem** [hand; part 3 now in Lean, for all n ≥ 1: `PatMat.Add.type_std_le_core`, see `../additive-lean/PLAN.md`]. Let n = 1 or 2, and let A be a nonempty matrix with n+1 rows, standard or not.
> 1. A has a realization, and v(A) lies in Core(R_n⁺).
> 2. If A[k] is not empty, then v(A[k]) < v(A).
> 3. So the standard matrices with n+1 rows have order type at most that of Core(R_n⁺).

For n = 1 this is the known size from below: the two-row matrices have type ≤ κ₂ = 1^∞ [Lean], and Core(R₁⁺) = 1^∞ [source: Wilken 2007]. **For n = 2: the three-row matrices embed into Core(R₂⁺).**

## 3. Proof

**What is used about R_n⁺** (Carlson 2009, Lemma 5.5 and Definition 5.3; "closed" means closed under the terms of normal forms). Let X be a finite set below a, and Y a finite set in [a, b), with X ∪ Y closed.

- (R1) If a <₁ b, there are cofinally many Y* below a such that X ∪ Y* is closed and X ∪ Y → X ∪ Y* is an isomorphism for 0, +, ≤ and preserves ≤₁ and ≤₂.
- (R2) If a <₂ t and there are cofinally many such Y* below a, then there are cofinally many below t.
- a <₁ b implies that a is indecomposable; and a <₁ b, a ≤ x ≤ b give a ≤₁ x.

Carlson works there with a variant of ≤₁, ≤₂. He notes that for finite languages α ≤ₖ β in the elementary sense gives the variant's condition, so (R1) and (R2) hold for both [source]. Since X ∪ Y* is closed, indecomposable points go to indecomposable points, and normal forms to normal forms.

**(I) Interval.** If g ⊲₁ c and g < z < c, then g ⊲₁ z. *Proof.* c = δ + v, z = δ + z′ with s < z′ < v.

**(S) Shift.** Let a be indecomposable, all terms of δ ≥ a, and a ≤ u < u′. Then δ+u ⊲ₖ δ+u′ holds exactly if u ⊲ₖ u′. *Proof.* Let u = δ₁ + s. If δ₁ ≠ 0, the pair (s, v) for δ+u, δ+u′ is the one for u, u′, by left cancellation. If u = s, terms of δ smaller than s may be absorbed; they are also absorbed by u′ ≥ s, and v = u′. The last terms do not change. If all of u, u′ are copied by (R1) or (R2) into a set below a (or below t), the same holds for ζ + u*, ζ + u′*, when all terms of ζ are ≥ a (or ≥ t); here v is put into the closed set. ∎

**Facts on matrices** [computation for the tests; most are the copy laws in Lean]. Let C be the last column of A, m the greatest row in which C has a parent, r that parent, A = G B C, and B = [r, C).

- (F1) Every column of B is r or has r as a 1-ancestor.
- (F2) If g ∈ G is a k-ancestor of a column of B, then g is a 1-ancestor of r and of C; and if k ≥ 2, then g is a 2-ancestor of r.
- (F3) In A[k]: inside one copy, and from G to a copy, the ancestors are those of A. If i in one copy is a j-ancestor of z in a later copy, then j < m, i is a j-ancestor of C in A, and z is r or has r as a j-ancestor in A.

**Realizations exist.** By the reflection theorem there are unboundedly many ordinals e whose segment is a Σₙ-elementary substructure of the whole structure R_n⁺ [hand, in ZFC]. For two of them, e < e′ gives e <ₙ e′, since both segments agree with the whole structure on Σₙ-formulas. Take increasing ones e₀ < e₁ < …, one for each column. They are indecomposable, so all relations ⊲ₖ hold.

**The step.** Let f realize A, with f(C) = c = v(A). Write f(r) = δ + a with a = last(f(r)). Then r ⊲ₘ c, so c = δ + b with a <₁ b. Let t = last(c), c = c₀ + t. I write y for f(y). All points of B and all copies made below lie in [r, c), that is, they are δ + u with a ≤ u < b.

*Points of G.* Let g ∈ G be a k-ancestor of y ∈ B. By (F2) g ⊲₁ c, so g ⊲₁ every later point below c, by (I). If k ≥ 2, then g ⊲₂ r, so last(g) < a, and last(g) can be put into X. Then last(g) < last(y) and last(g) <₂ last(y) pass to every copy of y. So (F2) and (R1), (R2) settle all relations from G, whenever a copy lies below c.

*Case 0: C has no parent.* A[k] is A without C, and its last value is below c.

*Case m = 1.* A[k] = G B B … B, without relations between copies. By (R1) for a <₁ b the set D of the u's has copies D* cofinal below a. Put copies δ + D* below r and above G, one after the other, and keep B as the last one. By (S) the relations inside copies hold. All is below c.

*Case m ≥ 2, common part.* It is enough to show

> (U) for every finite P ⊆ [r, c) and every η < c there is a copy P′ of P with η < P′ < c that keeps ⊲₁, ⊲₂, ⊲₃ inside P, and, if m = 3, last(z′) > last(y) whenever y ∈ P, y ⊲₂ c, z ∈ P, last(z) ≥ a.

For then let P₀ = B and Pⱼ₊₁ = B ∪ (a copy of Pⱼ as in (U), above B). Pⱼ realizes B₀ … Bⱼ. Inside the copy the relations are those of Pⱼ. From B to a later copy: let y ∈ B be a j-ancestor of z in a later copy. By (F3) j < m and y ⊲ⱼ c. If j = 1, then y ⊲₁ z by (I). If j = 2, then m = 3, and z comes from r or from a column with r as a 2-ancestor, so its last term was ≥ a; now (U) gives y ⊲₂ z. The last point is below c, as wanted.

*Proof of (U), m = 2.* Here t > a, since r ⊲₂ c. Let D be the closure of {u : δ+u ∈ P} together with the needed v's. Enlarge η so that η = c₀ + ξ + η* with all terms of ξ at least a, ξ < t, and η* < a. By (R1) take a copy D* of D with η* < D* < a. Put P′ = c₀ + ξ + D*. Since t is indecomposable and > a, P′ < c. By (S) the relations hold.

*Proof of (U), m = 3* (n = 2). Here a <₂ t. By (R1), copies D* of D are cofinal below a, since a <₁ b. By (R2) they are cofinal below t. Choose one above η′, where c₀ + η′ ≥ η, and above the finitely many last(y) < t with y ∈ P, y ⊲₂ c. Put P′ = c₀ + D*. By (S) the relations hold. If last(z) ≥ a, then last(z) belongs to the copied part, so last(z′) > η′ ≥ last(y). ∎

**The core.** Take a realization with last value v(A), and a finite closed set E that contains its range and all v's used. The isominimal copy of E is pointwise ≤ E and isomorphic to it, so it contains a realization of A with last value ≤ v(A), hence = v(A). So v(A) ∈ Core(R_n⁺). Part 3: every standard matrix below A arises from A by expansions, so v is strictly increasing on them.

## 4. Checks

- `scratch/check_rows.py`: (F1)–(F3) for all standard matrices reached with at most 8 columns from the chains with 2 to 5 columns (3,279 with two rows, 34,519 with three; k = 1, 2, 3), and for 120,000 random matrices. No exception.
- `scratch/check_sums.py`: (S), (I) and the arithmetic of copies, 201,741 random pairs below ω^ω. A first version failed: the program did not let v absorb terms of δ. The definition does allow it, and the corrected test passes.
- Against known values, n = 1. (0,0)(1,1)(2,2) asks for a <₁ b <₁ c with c ≥ b·ω, so a is at least the first point of the pattern a <₁ b <₁ b+b. That point is the Bachmann–Howard ordinal [source: Wilken's slides], and it is the least in every presentation, `howard_double_lower` [Lean]. This is also the usual size of the matrix [memory]. No case for n = 1 gives more than 1^∞.
- The proof must not give three rows for n = 1. It does not: (U) for m = 3 uses (R2), which is Σ₂.
- Why a direct choice fails. With "y <₂ y′" itself for row 3, the matrix (0,0,0)(1,1,1)(2,2,0) has the realization g <₂ r <₁ r·ω, but (0,0,0)(1,1,1)(2,1,1) would need two indecomposables r₁ <₁ r₂ above g. With <₂ between last terms one takes r and r + r* instead, with g <₂ r* < r.

What the programs do not check: (R1), (R2), and the choice of X, D and η in the step. These are by hand.

## 5. What follows

1. **Core(R₂⁺) has at least the order type of the three-row matrices** [Lean, `type_three_rows`; for the elementary relations, without Carlson 2009].
2. With the outside theorem and the readings of section 1, that is at least |Π¹₂-CA₀|. Then the claim that notations from the first ω weakly inaccessible cardinals cover Core(R₂⁺) would fail. The compensation conjecture is no longer needed for the conflict, and nothing here speaks against it. The slides' weaker sentence, that Core(R₂⁺) reaches beyond |KPI|, agrees with 1.
3. The links of this chain, and what each rests on:

| Link | Grade |
|---|---|
| three rows ≤ Core(R₂⁺), with (R1), (R2) and the copy in the core | Lean, for our `presents` and `sourceCore` |
| our definitions are Carlson's and Wilken's R₂⁺ and core | reading |
| three rows ≥ Π¹₂-CA₀ | outside theorem, Kreisel's theorem, comparison by reading |
| ω weakly inaccessibles < Π¹₂-CA₀ | reading, from Arai 2022 and the Stanford Encyclopedia |

**Second reading** (`../conflict-links/NOTE.md`, 25 December): all three links hold; Kreisel's theorem is not needed for the direction used; the text cited for the claim (Wilken 2020) could not be opened. (Opened on 25 December, afternoon: the same claim, p. 421, without proof; `../novelty/WALLS3-LITERATURE-2.md`, section 4.) So: the results do not fit the printed claim; nothing is said about an error in an argument.

Point 2 still rests on three links that are not in our Lean. Whether it goes into a text for outside is not decided here.

**In Lean** since `additive-lean`: `Ordinal.type (PatMat.StdLt (n+1)) ≤ canonicalCoreType n true` for n ≥ 1.

**Open.** Whether R_n⁺ reaches n+2 or more rows for n = 2. (n+1 rows for all n: proved, lanes D, F, B.)
