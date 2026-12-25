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
