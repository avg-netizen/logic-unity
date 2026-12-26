# Region U: a list for order 1

26 December 2026, lane F. Claim `foothills-u`. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Proofs in `NOTE.md`, `NOTE-2.md`, `NOTE-3.md`, `NOTE-4.md`, `NOTE-5.md`, `NOTE-6.md`, `NOTE-7.md`, `NOTE-8.md`; Lemma 1′ in `LEMMA-1.md`; Lean: `RoadFoothillsMinimal`, `-Powers`, `-Slots`, `-Sharp`, `-Height`, `-Heads`, `-Sums`, `-Few`, `-Steady`, `-Rule`, `-Types`, `-Tower`, `-RuleMod`, `-TowerMod`, `-PlaceMod`, `-Double`, `-Chains`.

| Question | Answer | Grade |
|---|---|---|
| Universal statements, order and ≤₁ | linear order and four laws; copying adds nothing | Lean |
| The same with 0, +, ω^x | the list of region S and five laws; sound and complete | Lean |
| The same with 0, + | the same with "x is not 0 and no sum of two smaller points" | hand |
| What replaces `picture` | the least covering is exact, over every base of terms in generators | Lean |
| Copying of n points at a time, order alone | exactly right for pictures with n + 1 points | Lean |
| Place for copying of n points, order alone | ω^{s(n)}, s(n) = rooted trees with at most n nodes; all below ω^ω | hand, computed to n = 9 |
| Copying of n powers of ω at a time over 0, + | n = 1: φ(ω, 0); all n together: ϑ(Ω^ω) | hand; upper bound Lean (`full`, `few`) up to the type of the pictures and the size of the classes |
| Copying of sets with ≤₁-chains of at most h points, order alone and 0, + | no h is enough; the place is the first point of the first chain with h + 1 points | Lean |
| Its value over 0, + | ω^ω, φ(ω^ω, 0) for h = 1, 2; h − 1 nested collapses, supremum κ* | hand for h ≤ 2 and the supremum, else sketch |
| All quantifiers, even over sets, order alone: (ε₀, <, ≤₁) | decidable; types of ω^a are constant for large a ≤ ε₀; the same for ω₁ and each countable ordinal | constancy for first-order sentences: Lean (`RoadFoothillsTower.sentences`); sets and the procedure: hand; procedure run for first-order depth 1, 2 |
| With + added, ≤₁ still over the order alone | undecidable already on ω^ω; on ε₀ it computes true arithmetic | hand, one step in print |
| With only "x and y reach equally far" added, on ε₀, first-order | computes true arithmetic | hand |
| All quantifiers, even over sets, ≤₁ over sums with + forgotten: (κ*, <, ≤₁) | decidable; the same for ω₁; far points cannot be compared | hand, on the names of region L; recursion run for depth 1, 2 |
| Do < and ≤₁ show the strength of the base? | no: (κ*, <, ≤₁ over sums) and a structure of type ε₀ (order with colours modulo ω^ω) have the same monadic theory | hand, on Lemma 1′ of `NOTE-5.md` |
| The recursion with a fixed start S | ends at σ·ε⁺(τ), never at a collapse | hand; S = ∅ and bare S of length ω^s, s < ε₀, Lean (`RoadFoothillsPlaceMod.place`) |
| Which addition to < and ≤₁ shows a collapse? | the colour "x reaches its double"; the monadic theory stays decidable. Arbitrary sets do not; one guessed binary relation does | false for bare ω^s: Lean (`RoadFoothillsDouble`); else hand, on Lemma 1′ |
| Do chains of points that reach their double count collapses? | no: none for a fixed stretch, else every length | Lean for sums and bare ω^s (`RoadFoothillsChains`), hand for M and M_D |
| Does anything count them? | chains of "x loses at a label that is a later power in its reach": 0 for M, 1 for two collapses, all for sums | hand, on the lowering of labels; n classes sketch |
| Comparing finite losses of far points | true arithmetic | hand |

## Outposts, ranked

1. **The theory of (ε₀, <, ≤₁) with all quantifiers.** *Climbed (`NOTE-4.md`):* decidable, even monadic. The first-order part is in Lean, with the rule for the reach. Left (near): the certificate in Lean, over `RoadFoothillsTypes.Cl`; how large c is for depth n.
1a. **The same for ≤₁ over 0, +, with + forgotten.** *Climbed (`NOTE-5.md`):* decidable, as far as the hand proof goes. Lemma 1′ has a self-contained text, `LEMMA-1.md`; two gaps closed. Left (near): a second reader for it; the certificate in Lean.
1c. **For which bases does the recursion of `NOTE-5.md` hold?** *Climbed (`NOTE-6.md`):* the base gives a law, a stretch S(x) for each point x; the law must be natural. Fixed: ε-numbers; outer: Bachmann–Howard; own: κ*. Fixed bare S is in Lean, and `NOTE-7.md` says which addition makes a collapse visible. Left (middle): marks at the end, for rule M; (near) Q that copies the past of many points at once; (middle) can one guessed map show all n collapses with a decidable theory? *Ninth climb (`NOTE-8.md`):* the colour does not count, the relation T does. Left (near): is the theory with T decidable; Lemma 1′ for bases with free points.
1b. **Which relation may be added to < and ≤₁?** *Answered in part (`NOTE-4.md`, section 5):* already "x and y reach equally far" gives arithmetic. Left (near): the theory with this relation restricted to points at a bounded distance, for example x and the next point with the same reach.
2. **Copying of n points over 0, +** (middle). *Climbed (`NOTE-2.md`):* no finite n is enough; the supremum over n is the small Veblen ordinal ϑ(Ω^ω), far below full copying. Left: the exact place for n = 2 (φ(ω², 0, 0)?).
2a. **Bounded length of ≤₁-chains** *Climbed (`NOTE-3.md`):* no length is enough; over 0, + each point more in the chain is one more collapse. Left (near): chains counted through the parameters too; the exact values for h ≥ 3.
2b. **Which bounds on copying keep a fixed number of collapses?** (middle). The number of new powers cuts off nesting, the length of chains cuts off depth. Region T finds rules with exactly n collapses from the side of the base. Is there one measure of a picture that explains both? First test: the place of ≤ₕ for rule M of region T. By `chain_below` chains of every length lie below its place, the Bachmann–Howard ordinal, so there a longer chain is no new collapse.
3. **∀∃ for order 1** (middle). Copying is a ∀∃ law. Over the order alone: do the list and copying for all n, with least points for definable classes, prove every true ∀∃-statement? Over 0, +, ω^x this is impossible for every computable list already without ≤₁ (region S, section 1).
4. **Other bases** (near). `exact` for a base given by a dilator: the list is then the theory of the terms, the four laws, and "points that reach further are generators".

Dead end: Catalan numbers for s(n) (ordered forests); only an upper bound.

Dead end: forests of height ≤ h with free labels, ordered as by Higman and Kruskal. Their type is too small from h = 3 on, because the reach of a point is a place in the same picture.
