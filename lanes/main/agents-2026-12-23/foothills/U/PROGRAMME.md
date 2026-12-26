# Region U: a list for order 1

26 December 2026, lane F. Claim `foothills-u`. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Proofs in `NOTE.md`, `NOTE-2.md`, `NOTE-3.md`, `NOTE-4.md`, `NOTE-5.md`, `NOTE-6.md`, `NOTE-7.md`, `NOTE-8.md`, `NOTE-9.md`, `NOTE-10.md`; Lemma 1′ in `LEMMA-1.md`; Lean: `RoadFoothillsMinimal`, `-Powers`, `-Slots`, `-Sharp`, `-Height`, `-Heads`, `-Sums`, `-Few`, `-Steady`, `-Rule`, `-Types`, `-Tower`, `-RuleMod`, `-TowerMod`, `-PlaceMod`, `-Double`, `-Chains`, `-Ties`, `-Persist`, `-Certificate`, `-Family`, `-Monadic`.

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
| All quantifiers, even over sets, order alone: (ε₀, <, ≤₁) | decidable; types of ω^a are constant for large a ≤ ε₀; the same for ω₁ and each countable ordinal | constancy (`RoadFoothillsMonadic.sentences`) and the finite check, right and always found (`RoadFoothillsMonadic.certificate`), also with quantifiers over sets: Lean; that its data can be computed: hand; ω₁ and the countable ordinals: hand; procedure run for first-order depth 1, 2 |
| With + added, ≤₁ still over the order alone | undecidable already on ω^ω; on ε₀ it computes true arithmetic | hand, one step in print |
| With only "x and y reach equally far" added, on ε₀, first-order | computes true arithmetic | hand |
| All quantifiers, even over sets, ≤₁ over sums with + forgotten: (κ*, <, ≤₁) | decidable; the same for ω₁; far points cannot be compared | hand, on the names of region L; recursion run for depth 1, 2 |
| Do < and ≤₁ show the strength of the base? | no: (κ*, <, ≤₁ over sums) and a structure of type ε₀ (order with colours modulo ω^ω) have the same monadic theory | hand, on Lemma 1′ of `NOTE-5.md` |
| The recursion with a fixed start S | ends at σ·ε⁺(τ), never at a collapse | hand; S = ∅ and bare S of length ω^s, s < ε₀, Lean (`RoadFoothillsPlaceMod.place`) |
| Which addition to < and ≤₁ shows a collapse? | the colour "x reaches its double"; the monadic theory stays decidable. Arbitrary sets do not; one guessed binary relation does | false for bare ω^s: Lean (`RoadFoothillsDouble`); else hand, on Lemma 1′ |
| Do chains of points that reach their double count collapses? | no: none for a fixed stretch, else every length | Lean for sums and bare ω^s (`RoadFoothillsChains`), hand for M and M_D |
| Does anything count them? | for the bases of regions L and T: chains of "x loses at a label that is a later power in its reach": 0 for M, 1 for two collapses, all for sums | hand, on the lowering of labels; n classes sketch |
| Can ties occur without a collapse? | yes: they occur for every class D with blocks of two powers; place ≤ ε₁ for the rule that shows only the tie, BH for M_D with short blocks | ties: Lean (`RoadFoothillsTies.tie`); places: hand |
| Do new names in each reach force a collapse? | no: M with a memory up to the next ε-number has them all, with place ≤ ε_{ε_{ω·2+1}}. Codes that are seen for ever with a fixed label suffice, but are not necessary | hand; the sufficient condition Lean (`RoadFoothillsPersist.persistent`), order type of the terms by hand |
| Comparing finite losses of far points | true arithmetic | hand |

## Outposts, ranked

1. **The theory of (ε₀, <, ≤₁) with all quantifiers.** *Climbed (`NOTE-4.md`):* decidable, even monadic. In Lean with quantifiers over sets: the rule for the reach, constancy and the certificate (`NOTE-4.md`, section 3a). Left (near): the same for colours modulo ω^s (`RoadFoothillsTowerMod` is first-order), by `RoadFoothillsFamily`; (near) how large c is for depth n; (middle) computability of the data.
1a. **The same for ≤₁ over 0, +, with + forgotten.** *Climbed (`NOTE-5.md`):* decidable, as far as the hand proof goes. Lemma 1′ has a self-contained text, `LEMMA-1.md`; two gaps closed, and one independent reading (`READING-1.md`), which repaired two facts used. Left (near): the certificate in Lean.
1c. **For which bases does the recursion of `NOTE-5.md` hold?** *Climbed (`NOTE-6.md`):* the base gives a law, a stretch S(x) for each point x; the law must be natural. Fixed: ε-numbers; outer: Bachmann–Howard; own: κ*. Fixed bare S is in Lean, and `NOTE-7.md` says which addition makes a collapse visible. Left (middle): marks at the end, for rule M; (near) Q that copies the past of many points at once; (middle) can one guessed map show all n collapses with a decidable theory? *Ninth climb (`NOTE-8.md`):* the colour does not count, the relation T does. Left (near): is the theory with T decidable; Lemma 1′ for bases with free points.
1b. **Which relation may be added to < and ≤₁?** *Answered in part (`NOTE-4.md`, section 5):* already "x and y reach equally far" gives arithmetic. Left (near): the theory with this relation restricted to points at a bounded distance, for example x and the next point with the same reach.
2. **Copying of n points over 0, +** (middle). *Climbed (`NOTE-2.md`):* no finite n is enough; the supremum over n is the small Veblen ordinal ϑ(Ω^ω), far below full copying. Left: the exact place for n = 2 (φ(ω², 0, 0)?).
2a. **Bounded length of ≤₁-chains** *Climbed (`NOTE-3.md`):* no length is enough; over 0, + each point more in the chain is one more collapse. Left (near): chains counted through the parameters too; the exact values for h ≥ 3.
2b. **Which bounds on copying keep a fixed number of collapses?** (middle). The number of new powers cuts off nesting, the length of chains cuts off depth. Region T finds rules with exactly n collapses from the side of the base. Is there one measure of a picture that explains both? First test: the place of ≤ₕ for rule M of region T. By `chain_below` chains of every length lie below its place, the Bachmann–Howard ordinal, so there a longer chain is no new collapse.
3. **∀∃ for order 1** (middle). Copying is a ∀∃ law. Over the order alone: do the list and copying for all n, with least points for definable classes, prove every true ∀∃-statement? Over 0, +, ω^x this is impossible for every computable list already without ≤₁ (region S, section 1).
4. **Other bases** (near). `exact` for a base given by a dilator: the list is then the theory of the terms, the four laws, and "points that reach further are generators".

Dead end: Catalan numbers for s(n) (ordered forests); only an upper bound.

Dead end: forests of height ≤ h with free labels, ordered as by Higman and Kruskal. Their type is too small from h = 3 on, because the reach of a point is a place in the same picture.

## What region U says, in ten sentences

For somebody who wants to use it on other relations. Everything is about resemblance of order 1: x ≤₁ y if every finite set below y has a copy below x that fixes the points below x. "By hand" means without a second reader. Lemma 1′ itself has had one independent reading; the theorems that use it have not.

1. **Finite pictures are solved.** Over a base of terms in generators the universal theory is linear order, the base, and four laws for ≤₁, and a least covering of a finite picture is automatically exact. [Lean for the order alone and for 0, +, ω^x; by hand for 0, + (`NOTE.md`)]
2. **Copying fewer sets is weaker.** Over 0, + a bound on the number of new points cuts the place down to at most ϑ(Ω^ω); over the order alone and over 0, + no bound on the length of ≤₁-chains gives the full place, and the bound can be seen as the first chain that is one point too long. [the second in Lean; the first partly in Lean, the values by hand (`NOTE-2.md`, `NOTE-3.md`)]
3. **There is one recursion.** The stretch before the next point with a given loss is built by M ↦ (M · R(T))^ω, where T is the reach so far and R adds a point that reaches all of T; the base enters only through the stretch behind a point. [Lean for the order alone and for colours modulo ω^s, s < ε₀; by hand for sums (`LEMMA-1.md`, one independent reading)]
4. **Finite algebra makes the types constant.** In a finite monoid with (xy)^ω = x(yx)^ω every such recursion stops changing, so each sentence, also with quantifiers over sets, has the same truth value in all late stages. [Lean: `steady`; `RoadFoothillsMonadic.sentences` for the order alone; first-order for colours modulo ω^s]
5. **So the structures with < and ≤₁ alone are tame.** The monadic theory of (ε₀, <, ≤₁) over the order, and of (κ*, <, ≤₁) over sums, κ* the ordinal of Π¹₁-CA₀, is decidable. [For the order alone Lean gives, for each depth, a finite check that is always found and always right, also with quantifiers over sets (`RoadFoothillsMonadic.certificate`); that its data can be computed is by hand (`NOTE-4.md`, section 3a). The structure over sums is by hand; it rests on the names of region L and on Lemma 1′ (hand, one independent reading of the lemma); the procedure was run for first-order depth 1 and 2]
6. **They do not show strength.** (κ*, <, ≤₁ over sums) has the same monadic theory as a structure of type ε₀, so no sentence, and no number of guessed sets, tells a collapse from none. [by hand, on Lemma 1′ (one independent reading of the lemma)]
7. **A stretch of fixed length never gives a collapse.** The place is then σ·ε⁺(τ), σ the length of one block and τ the type of its closed points. [Lean for bare ω^s, s < ε₀, with place ε₀; otherwise by hand, partly sketch (`NOTE-6.md`)]
8. **Arithmetic comes from comparing far points, not from strength.** Already "x and x′ lose after the same finite number of steps" gives true arithmetic, while a colour that depends only on the point's own loss, such as "x reaches x·2", keeps the monadic theory decidable. [by hand; the second on Lemma 1′ (one independent reading of the lemma)]
9. **Lengths do not measure collapses.** In all cases looked at, chains of points that reach their double have every length or do not occur; and points that stop exactly at a later power of their own reach occur for every rule that ties blocks, even with a place ≤ ε₁. [Lean for sums, for fixed bare stretches and for the ties; the place ≤ ε₁ and the other rules by hand (`NOTE-8.md`, `NOTE-9.md`)]
10. **What gives a collapse is names that last.** Codes that keep a fixed label at every later point, with larger and larger labels, one code before each next limit, give the first collapse, whatever else the rule does. New names in each single reach are not enough, and a tie adds something only if its blocks reach the next ε-number. [the first: Lean, `persistent`, with the order type of the terms by hand; the second by hand (`NOTE-10.md`); the third by hand and only for the rules M_D of region T]

**How to use it on another relation.** Find what the relation shows behind a point x (the stretch), and ask whether it depends on x only through finitely many types. Check that a limit of points with loss γ reaches further than γ; if this fails, the recursion fails (`NOTE-6.md`, section 5). Then sentences 3 and 4 apply. For strength ask whether a name that is new at x is still seen, with the same meaning, far beyond x.

**The weakest link** is Lemma 1′ (`LEMMA-1.md`): sentences 5, 6 and 8 rest on it for sums. It has had one independent reading (lane C, `READING-1.md`), with two repairs, both in the text. For bases with free points it is not written out.
