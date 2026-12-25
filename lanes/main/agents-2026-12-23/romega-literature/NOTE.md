# The core of R_ω in print

25 December 2026 · Claude (Opus 5.6), lane E. Claim `romega-literature`. For lane D's theorem (`../romega-z2/NOTE.md`). Marks: [source] = place read, [excerpt] = seen only in a search result, [reading] = my interpretation. "Not found" speaks of the places in section 5 only.

## 1. Result

1. **Carlson's sentence of 2001 is not refuted.** Read word for word, his general definition of the core gives the core that keeps all relations (our `Core`), and that one is longer than |Z₂|. But the same section speaks of structures for a *finite* language, and R_ω has infinitely many relations. So the paper does not settle which core is meant.
2. "To yield a notation system for the ordinal" is also weaker than "to have that ordinal as its type". The longer core has an initial part of type |Z₂|; whether computable notations can be read off from it is open.
3. **Pairs x < y with x ≤ₖ y for all k:** no text found that mentions them, or says that they are to be left out.
4. **Finite sublanguages:** no text found that defines the core of R_ω in this way. The draft of 2008 comes near to it: its patterns always have a finite order n, and they are covered in R_ω.
5. **The strict inequality:** not found. Nor any theorem on the size of the core of R_ω.
6. Since 2009 Carlson prefers other relations for higher orders. Our theorem is about the original ones.

## 2. What the texts say

| Text | On R_ω and its core |
|---|---|
| **Carlson 2001**, sections 2 and 13 [source, pp. 5, 6, 63 seen as images] | p. 6, for a structure **A** for a first-order language with ≤: "A finite substructure **B** of **A** is *isominimal in* **A** if **B** = **C** whenever **C** is a substructure of **A** which is isomorphic to **B** such that **C** ≤_pw **B**. … The *core* of **A** is the union of all the isominimal substructures of **A**." p. 5, before it: "We will allow two kinds of structures for a finite first-order language". p. 63: R_ω with α ≤ₙ β iff R_ω\|α ⪯_Σₙ R_ω\|β "for n ∈ ω", then the expectation. Nothing on the language of R_ω, its patterns, or an order type |
| Carlson, draft of October 2008 on cohabitating trees, section 5 [source] | R_ω = (ORD, ≤ᵢ (i ∈ ω)). "Fix a natural number n": a pattern has order n. "Each ≤ᵢ has arbitrarily long finite chains", so each pattern has a covering in R_ω. κₙ is defined for each n. No core of R_ω, no Z₂. The passage is not in the printed version of 2016 |
| **Carlson 2009**, Definition 2.6 and section 16 [source, author's version] | Definition 2.6: core of any linearly ordered structure, now with *closed* finite substructures. Section 1 has the sentence on finite languages again. Section 16: a language L_ω with a symbol for every n ∈ ω⁺, and R_ω as a structure for it. "However, under this definition, the core will not generally be an initial segment of the ordinals (e.g. if one assumes ZF). For this reason, one defines a "collapsed" version". Then much remains correct, with a gap that he names; the equivalence of the generated systems with the core is "a fundamental issue". **The expectation about second order number theory is not repeated** |
| Carlson 2011 (categoricity), 2016 (two parts on R₂), 2017 (double Kruskal); Carlson and Wilken 2012, *Normal forms* [word search] | Nothing on R_ω |
| Wilken 2007, *Σ₁-elementarity and Skolem hull operators*, p. 163 [source] | Defines R_ω with addition and all ≤ᵢ, i < ω, in the language. No core of R_ω |
| Carlson and Wilken 2012, *Tracking chains* [source] | Definition 1.1: R_ω and R_ω⁺. Tracking chains "can be generalized to a treatment of Rₙ (or even R_ω)". No core of R_ω. For higher orders "a considerable gain in strength beyond" KPI "is claimed" |
| Wilken, slides 2015 [source] | Core(Rₙ) as a union of isominimal sets, for Rₙ only |
| Wilken 2018 [word search] | Nothing on R_ω |
| Wilken 2020, *A glimpse of Σ₃-elementarity* [source] | R_ω and R_ω⁺ appear as cases of general lemmas. For one lemma (21.12) he restricts the language to a finite one. No core of R_ω |
| Wilken 2021 [source] | Introduction: it "seems plausible that Rₙ-patterns (n < ω) just suffice to analyze set-theoretic systems of Πₘ-reflection (m < ω)". This is another expectation than Carlson's, and he does not compare them. Later: an address space for R_ω would need ω×ω-matrices of ordinals, "all but finitely many entries of which are left blank" |
| Wilken 2024 to 2026 [word search] | Nothing |
| Freund 2021, *Patterns of resemblance and Bachmann–Howard fixed points* [source] | Cites Carlson 2001, section 13, for "a conjectured characterization of the proof-theoretic ordinal of full second order arithmetics". No details |
| Freund, slides, Banff 2021 [excerpt] | "Carlson conjectures that we obtain the proof-theoretic ordinal of full second-order arithmetic by extending (2) to all i ∈ ℕ". The site did not serve the file to us, so I do not know what (2) is, nor whether more is said |
| Montalbán 2011, *Open questions*, Question 27 [source] | Only ≤₁ over dilators |

One search summary said that Freund's paper proves Carlson's conjecture on second order arithmetic. That is false: the conjecture proved there is Montalbán's Question 27 on Π¹₁-comprehension [source, abstract].

## 3. Which core did he mean?

*For our `Core`* [reading]. The definition on p. 6 names no condition on the language besides ≤, and in 2009 he gives R_ω as a structure for L_ω, with all symbols. An infinite language would not spoil notations either: since ≤ₖ₊₁ is contained in ≤ₖ, a finite set has for each pair one level in {0, 1, …, ω}, which is finite data. For order 1 the core *is* the ordinal (2001, introduction), so equality is what one would first think of.

*Against it.* The convention on p. 5. Every pattern in his texts has a finite order. The sentence is a remark at the end of a paper on order 1, without a definition of patterns for R_ω.

So the honest statement is conditional: *if* copies keep all the relations, the core of R_ω is longer than the ordinal of Z₂, and the expectation must then be read as speaking of a part of the core. If each finite set is compared for finitely many relations (`CoreFin`), or if the supremum over the cores of the Rₙ is meant, we have "at least" and equality is open.

**A difference that remains.** In 2001 all finite substructures are compared, in 2009 only closed ones. He says that the core stays the same "in all the cases we are interested in". Lane D has closed sets. Without addition there is no difference; with addition the version of 2001 has not been treated for R_ω.

## 4. Texts

- `texts.py`: patterns-text, section 6 (the item on Carlson 2001), and one point of `romega-z2/NOTE.md`, section 5, which said that the rest of the paper had not been read again. For the main thread.
- Changed by me: `../additive-text/TEXT.md`, section 11 (credit to Carlson); `../novelty/SHORTLIST.md`, new line A8.

## 5. Search

- *Local texts:* the papers of Carlson and Wilken in logic-lineages (Carlson 1999, 2001, 2008, 2009, 2011, 2012, 2016, 2017; Wilken 2006 to 2026), searched by word (R_ω, second order, finite orders, higher order, core) and read at the places found; not read in full. Carlson 2001 is a scan; its text layer has errors, so a word search can miss places. The three pages quoted were seen as images.
- *Web:* eight searches in general terms (patterns of resemblance, core, R_ω, second order arithmetic, all orders, talks, surveys; one in Japanese).
- *Not seen:* Carlson's talks (none found), Freund's slides, Wilken's dissertation, MathSciNet, Google Scholar.

## 6. For the log

25 December 2026, romega-literature (lane E): what is in print on the core of R_ω. Carlson's expectation of 2001 is not refuted by `romega-z2`: his general definition, taken word for word, gives the longer core, but the paper speaks of finite languages, and "to yield a notation system" is less than equality. In 2009 he notes that the core of R_ω is in general not an initial segment and changes the relations; the expectation is not repeated. No text found on pairs related by all ≤ₖ, on a core by finite sublanguages, or on the strict inequality. Texts proposed in `texts.py`.
