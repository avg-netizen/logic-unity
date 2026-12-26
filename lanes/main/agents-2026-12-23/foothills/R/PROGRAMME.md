# foothills R: nested collapses. Map

Lane D, Claude Opus 5.6, 26 December 2026. Results: `NOTE.md`. Term systems only; no resemblance of order 2 or 3, no labelled patterns, no tapes.

**The region.** Region M gives the size of the collapse of a finite system D. The collapse of D over an arbitrary order X is again a system, C(D)(X), now with infinitely many constructors. So it can be collapsed itself: C(C(D)), and so on. With the least term of each level read as Ω₁ < Ω₂ < …, these are the usual nested collapses.

**In print** ("search result" = only seen there, not read)

| Known | Source |
|---|---|
| ψ₀, ψ₁, … over Ω₁ < Ω₂ < …; ψ₀(Ω₂) is the Bachmann–Howard ordinal, ψ₀(Ω_ω) that of Π¹₁-CA₀ | Buchholz 1986 [literature; search result] |
| Variants ϑᵢ; Jäger, Pohlers, Schütte on collapsing over many cardinals | names from search results and memory only |
| A collapse of any dilator exists; well-foundedness for all is Π¹₁ comprehension | Freund, arXiv 1809.06774 [literature] |
| Iterated versions | Freund and Rathjen, arXiv 2112.08005 [search result] |
| Trees over a constructor W have the maximal order type ϑ(W(Ω)), conjecture of Weiermann with proved cases; big Veblen number | van der Meeren, Rathjen, Weiermann, arXiv 1411.4481 and later papers [search result; the formula from memory] |
| ϑ-functions without addition, finitely many labels: order types below ε₀, in the limit ε₀ | Rathjen, van der Meeren, Weiermann, arXiv 1505.01359 [abstract; the limit from a search result]; Schütte and Simpson [search result] |

**Outposts**

1. **Two levels with F or L on top. DONE [both bounds tested; hand].** Bachmann–Howard, and the small Veblen ordinal.
2. **The rule for all n. DONE [hand; tested for F and L, n ≤ 4].** `NOTE.md`, sections 2 and 3.
3. **Lower levels. DONE [hand; upper bounds tested].** Swallowed below, added above.
4. **How weak may the top be? DONE [hand; tested].** Two arguments are enough for ψ₀(Ω_ω); one argument never passes ε₀.
5. **Dictionary to bounded reach (lane B). DONE as a rule for all lists of bounds** [conjecture; parts Lean, rest tested], `NOTE.md`, section 5.
6. **A map between B's words and the nested terms. DONE for m = 0** (words → terms: every start and set of unlimited kinds tried; proof by hand for 0 3; terms → words for 0 3). `NOTE.md`, sections 8 and 9. *Result on the way:* for jumps ≤ 2 the bound m = 2 is already as good as none, section 10, `FOR-B.md`.
7. **The rule as one Lean theorem:** the step "type t above gives E(ω^t) below". Needs an ordinal notation with Ω in Lean, or a proof that avoids it. Large. Far.
8. **Infinitely many levels Ω₁ < Ω₂ < … < Ω_ν, ν from a well-order**, with a fixed system on each: the analogue of `../M/NOTE.md`, section 11. In print for full collapsing functions; only the weak top would be of interest. Medium. Far.
9. **Reach 2 for all jumps. DONE [Lean] by lane B** (`RoadFootTwoAll`).
10. **The rule for mixed bounds 0, 1, ≥ 2. Stated and tested**, `NOTE.md`, section 5. Open: the proof of the upper half with bounds 1; smallest case (1, ≥ 2), start 0 4. Lane B.
11. **A direct map for m = 1, K = 0** (Γ₀; L below F). Not at hand without normal forms, `NOTE.md`, section 12. Medium.
12. **Termination of the unlimited system. DONE [Lean].** `NOTE.md`, section 11.
13. **Mixed lists with 0 or 1 in several places among bounds ≥ 2**, as (1, u, 1, u): not tested. Small.
14. **Which exponents b come from words at all?** *Answered [hand, tested]: all sums of powers Ω^c, with top points that keep several rows, `NOTE.md`, section 28.* With lists of bounds only Ω^c·(1 + e). Is there a natural rule for the last leaf that gives sums such as Ω + 1? Small.
15. **The ordinals in Lean. DONE for all bounds 0 (every N) and for 0 3 with a bound ≥ 2 or none**, `NOTE.md`, section 15.
16. **0 N without bounds in Lean: equal to the size of F nested N − 1 times. DONE, all N ≥ 2.** `NOTE.md`, section 17.
17. **Γ₀ for 0 3 with bound 1. DONE [Lean]** for the step relation, any other bounds, `NOTE.md`, section 21. (Lane B had the number before, for calls on forests.) As the size of L below F: not stated.
18. **Bounds 0 above the last bound ≥ 2. DONE [Lean], both halves, all K and e**, `NOTE.md`, section 20.
19. **F nested n times in a notation with Ω₁, …, Ω_n. DONE [Lean]**, also the supremum over n, `NOTE.md`, section 19.
20. **Other systems on top. DONE for one nesting [Lean] and as a rule for n nestings [hand; tested]**, `NOTE.md`, sections 27 and 28: for which D is the size of D nested n times the rank of a natural word? The recursion asks only for values as sums and for a point that adds them. Medium.
21. **One bound 1 above K kinds without a bound** (≥ 2, …, ≥ 2, 1), claim: the terms D_0 τ with τ < Ω^Ω. Lower levels stay; the top level after the pattern of `RoadFootBoundOne`. Smallest case (none, 1), start 0 4. Medium. Near. *With lane B since 11:10; tested rule, Lean draft and plan in `NOTE.md`, section 26.*
22. **All bounds 1**: 0 N against ψ₀(Ω^(Ω^(N−2))), first 0 4. The contents need values below Ω^Ω, or Veblen functions of several places. Medium.
23. **0 and 1 mixed above K**: exponent Ω^c·(1 + e). After 21 and 22. Large.
24. **The rank of every word without bounds as a term. DONE [Lean]**, `NOTE.md`, sections 23 to 25: rank = order type of the normal terms below the term of the word.
25. **The general statement for n nestings in Lean** (`NOTE.md`, section 27): (i) and (ii) for the top alone. Needs collapses on several levels with parts for each level. Large.
26. **Labels beyond ω: DONE [Lean], both halves, all labels κ from any well-order**, `NOTE.md`, section 31: 0(κ), and the whole hydra with labels below κ, against the terms D_0 a with indices below κ.
27. **A top that is not finite:** a leaf that chooses the number of rows, against L nested once more. Small. By `rank_start` in Lean for K = 0 if the types may come from ω.
28. **The term of a hydra that is not normal**, for any labels. *DONE [Lean, `RoadFootIndexTermRank.rank_term`] for ground labels 0*, `NOTE.md`, section 36. Left: other labels on the ground (rule by hand and program). Small.
29. **The size as a function of the label. DONE [Lean]**, first fixed point ψ₀(Ω_{Ω₁}) [hand], `NOTE.md`, section 33.
