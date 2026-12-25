# conflict-links: the three links outside Lean, judged from the sources (lane D, 25 December 2026)

The chain: |Π¹₂-CA₀| ≤ order type of the standard three-row matrices ≤ order type of Core(R₂⁺) [second step Lean, `Add.type_three_rows`], against a printed claim that puts Core(R₂⁺) below the notations from ω weakly inaccessible cardinals.

| Link | Judgement |
|---|---|
| 1. Our `presents (· ≤ 2) true` and `canonicalCoreType 2 true` are Carlson's R₂ of 2009, Wilken's R₂⁺, and its core | **holds** |
| 2. The outside theorem speaks of the same three-row matrices, and of Π¹₂-CA₀ with set induction only | **holds**; for the direction needed Kreisel's theorem is not used |
| 3a. The claim is in print, for this structure and this core | **holds**; it is a claim ("We claim"), without proof there, and called future work |
| 3b. Notations from the first ω weakly inaccessible cardinals lie below \|Π¹₂-CA₀\| | **holds** [source and hand]; "the notation system" is not defined in the paper |

So no link breaks, and the conflict stands as a conflict between a theorem (Lean, twice, plus these readings) and a printed claim whose proof is not printed in the texts I could open.

## Weak points first

* **Not opened:** G. Wilken, *A glimpse of Σ₃-elementarity* (2020), cited in the claim as "[61]". (Opened on 25 December, afternoon: the same claim, p. 421, without proof; `../novelty/WALLS3-LITERATURE-2.md`, section 4.) Springer's page is not readable without access, and I found no free copy. If a proof or a different wording of the claim is there, I have not seen it. An OIST annual report (2023) was also not readable (the server asks for a browser check; I did not go further).
* I had read lane B's note once for `additive-general` before this order. So my judgement is not blind. I made it from the sources before opening sections 1 and 5 again; section 4 below compares.
* Carlson 2009 was read in the author's file "October 16, 2008" from his page, not in the journal's print. Page numbers are those of that file.
* 3b is a proof sketch by hand on quoted theorems, not one quoted sentence that says it.
* All of this is reading by one reader.

## 1. Structure and core: holds

**Structure.** Carlson 2009, p. 1–2: R₀ = (ORD, 0, +, ≤); R₂ = (ORD, 0, +, ≤, ≤₁, ≤₂), "α ≤ₙ β iff (α, 0, +, ≤, ≤₁, ≤₂) ≼_Σₙ (β, 0, +, ≤, ≤₁, ≤₂) for n = 1, 2", and "interpret + by the graph of ordinal addition rather than the function". Wilken 2021, p. 6 (arXiv v5): R₂⁺ = (Ord; 0, +; ≤, ≤₁, ≤₂).
Ours (`Patterns.lean`): atoms =, ≤, the rows, and `add i j l` for v i + v j = v l; the formulas have at most k blocks of bounded variables, a quantifier-free matrix, and parameters below the smaller ordinal; the values of the variables lie below the bound.
* 0 is not an atom, but x = 0 is the atom x + x = x. So the language is the same.
* Row 0 is ≤. "At most k blocks, starting with ∃, and negation" is Σₖ-elementarity.

**Closed, isominimal, core.** Carlson, p. 2: closed means that each additively decomposable α ∈ P has ξ, η ∈ P below α with α = ξ + η. This is `AddClosed` word for word. Definition 2.6 (p. 7): B is isominimal if it is the only closed C ≅ B with C ≤_pw B; the core is the set of elements of isominimal substructures. This is `SignedMinimal` and `sourceCore`: the diagram records all rows in both directions, the zero and the graph of +.
* In the introduction (p. 2) minimality is among *all* finite copies, closed or not. Carlson says that the core is the same (p. 7), with the reason for (ORD, 0, ≤, +) on p. 68–69.
* Wilken's core is "the union of pointwise minimal instantiations of all finite isomorphism types", with the notions from Carlson (p. 6, said there of R₂).

**Two versions of the relations.** From Definition 5.4 (p. 20) on Carlson uses other relations, by finite sets. Wilken points to this (2021, p. 6). It makes no difference for the order type: Carlson, *Categoricity for Patterns of Order 2* (arXiv 1104.1686), Corollaries 0.8 and 0.9 (p. 7–8): the cores of the two versions are isomorphic. Our relations are those of the introduction, which are also Wilken's.

**Which ordinals count.** We take the order type of the set. For Carlson's second version the core is an initial segment (Theorem 14.14, p. 71), so it is itself that ordinal. For the claim in link 3 it does not matter whether the core is an initial segment: if a segment of type σ contains the core, the type of the core is ≤ σ.

## 2. The outside theorem: holds

Source: hzyhhzy, proof-theoretic-ordinal-results, commit dc3aa065, files `bms-bounds/Fragment.lean`, `RowLimit.lean`, `Forest.lean`; the matrices from apgoucher/z2_eq_bm4, fd800ecc, `Source/Foundation/BMS/Reference.lean`. That the project compiles is from `../outside-z2/NOTE.md`.

**Theory.** `theory n` has the basic axioms, extensionality, **the single induction axiom for sets**, and comprehension with set and number parameters for prenex formulas with at most n blocks of set quantifiers, the first universal, and an arithmetic matrix. For n = 2 this is Π¹₂-CA₀. No bar induction, no full induction scheme.

**Ordinal.** `pto n` is a supremum over arithmetically defined decidable strict total orders of ℕ for which `theory n` proves the least element principle. That the order is total and decidable must only be true, not provable. So the class contains the presentations of the usual definition [reading], and |Π¹₂-CA₀| ≤ `pto 2` is immediate. Kreisel's theorem is needed only for the converse, which the chain does not use.

**Matrices.** `rowLimit 3` is the order type of all generated matrices with at most 3 rows; generated means from (0^h)(1^h), h arbitrary; zero rows at the bottom are removed. Ours, `StdLt 3`: three rows always, generated from (000)(111)…(kkk).
* Same expansion: [computation] `scratch/check_bm4.py`, both definitions written over literally: 2,912 standard matrices with three rows and at most 7 columns, 8,736 expansions, no difference after removal of zero rows; different matrices stay different.
* Same set: (0000)(1111)[t] = (000)(111)…(ttt) (computed for t ≤ 5; clear from the definition), and `rows_iff_below_seed` there says that the matrices with at most 3 rows are exactly those below (0000)(1111). So both sets are the matrices reached from these chains, and both orders are "reached by one or more expansions". Hence type(`StdLt 3`) = `rowLimit 3` = `pto 2` [hand].

## 3. The printed claim

**3a. Where and how strongly.** One author, G. Wilken; the structure is R₂⁺, with addition.

| Text | Words |
|---|---|
| Slides, Singapore, 17 April 2015, "Pattern Notations" | "It is conjectured that Core(R₂⁺) reaches beyond \|KPI\| and that Core(R₃) has the same order type (future work)." |
| *Pure patterns of order 2*, APAL 169 (2018), last paragraph before the acknowledgements (p. 24 of the OIST file, p. 23 of the arXiv file; also in arXiv v1 of 2016) | "A subject of ongoing work is to verify our claim that the core of R₂⁺ matches the proof-theoretic strength of a limit of KPI-models, which in turn axiomatize admissible limits of admissible universes." |
| *Pure Σ₂-elementarity beyond the core*, arXiv 1710.01870, v3 (2019), introduction | "We claim that the segment of countable ordinals denoted by the Skolem-hull notation system derived from the first ω-many weakly inaccessible cardinals covers (the domain of) Core(R₂⁺)." |
| The same, v4 and v5 (2021), p. 6, and the OIST file of the final APAL version (172, 2021, 103001), p. 7 of the file | "We claim, as in [61], that …" (the same words). Then: "The analysis of R₂⁺ is a topic of future work and requires a generalization of ordinal arithmetical methods". |

So it is a claim, twice called future or ongoing work, with no proof in these texts. The sentence of 2021 is an upper bound for the core, and this is what our result contradicts. "Matches" (2018) says both directions. The conjecture on the slides agrees with our result.

**Later texts.** arXiv 1710.01870 has no version after v5 of 9 June 2021. Three later arXiv papers of the author (2410.15953, 2511.04526, 2609.24214) do not mention R₂⁺ [text search]. Searches found no correction, no withdrawal and no later talk [search, not complete].

**3b. The size.** Let W be KPi with the axiom "there are ω many recursively inaccessible ordinals". For one inaccessible cardinal the notations give |KPI|, and KPI has the strength of Δ¹₂-CA + BI [source: Wilken 2021, p. 6; Stanford Encyclopedia, Proof Theory, appendix D]. In the same way the notations from the first ω of them stay at or below |W| [reading; the paper does not define the system].

|W| < |Π¹₂-CA₀|:
1. T := KPℓʳ + "M is transitive and M ≺_Σ₁ V" has the same ordinal as Σ¹₂⁻-CA + Π¹₁-CA₀, that is, Σ¹₂ comprehension without parameters on top of Π¹₁-CA₀ [source: Arai, arXiv 2208.12944v11, Theorem 1.5, p. 2]. That theory is part of Π¹₂-CA₀. So |T| ≤ |Π¹₂-CA₀|.
2. In T, M is a model of KPi [source: the same, p. 2]. Its height κ is therefore recursively inaccessible in V. For γ < κ the Σ₁ statement "there is a recursively inaccessible ordinal above γ" holds in V, by κ, so in M. So M has cofinally many of them and is a model of W [hand].
3. T proves this for the set M, so T proves that each order which W proves to be a well-order is one: M satisfies "there is an isomorphism with an ordinal", and this is absolute. The ordered sum of all these orders, over the proofs in W, is recursive, and T proves that it is a well-order. So |W| < |T| [hand].

The Stanford Encyclopedia says the same in general terms: "The strength of (Π¹₂-CA) dwarfs that of (Δ¹₂-CA)+BI". That sentence is about the theory with full induction; steps 1 to 3 avoid this.

The margin is large: M is even Πₙ-reflecting for all n. So a small change in what "derived from the first ω-many" means would not remove the conflict.

## 4. Comparison with `additive-rows/NOTE.md`, sections 1 and 5

Same result on all three links. Differences:
* The table in section 5 there asks for Kreisel's theorem in "three rows ≥ Π¹₂-CA₀". It is not needed for this direction (section 2).
* The two versions of the relations in Carlson 2009, and his Corollaries 0.8 and 0.9 that settle them, are not mentioned there. They belong to link 1.
* That "covers" is an upper bound for the order type also if the core is not an initial segment is worth a line there.
* Step 3 of 3b (strictness) is not spelled out there.

## 5. What may be said, and what not

* May be said, with these readings: our theorem and the outside theorem together give |Π¹₂-CA₀| ≤ type of Core(R₂⁺); this does not fit the printed claim of 2021.
* Not to be said: that the author's argument has an error. No argument is printed in the texts I opened, and the text cited for it was not opened.
* The value of Core(R₂⁺) is not known from this; only the lower bound.

## 6. Files

`scratch/check_bm4.py`, `scratch/check_bm4.log`. The papers are in `~/.cache/logic-unity-scratch/D/cl/`, not in the repository.
