# WILKEN-BRIDGE, first step: source, target, operation

Paper work only, nothing new in Lean. Read: `ROADMAP-DETAILS.md`, the notes named below, the Lean statements of the main theorems, and the local texts of Wilken's papers (statements only, not their proofs). [as filed] = a Lean theorem described by its note, not rebuilt or audited here.

## 1. Answer

**The target should stay where it is.** Nothing in the programme would use the bridge, neither the full one nor the next step of it.
- Its first user, HEIGHT, is done without it: C = A = W = O (A-R1805, 1816, 1819).
- Stage 0 (pure R₂) lacks nothing in our table. The four benchmark results (occurrence, least copies, comparison, agreement) are proved there and do not wait for values of κ or μ (N:stages).
- The full correspondence between R₂ and the arithmetic is a published theorem *(source, section 3)*. The bridge would be a check of it in Lean, along another route.

There is a well-defined next theorem with a good chance (section 5), if the user wants the line continued for its own sake.

**Errors in DETAILS, "WILKEN-BRIDGE".**
- A-R2295 does not belong there. It is about names for ranks of Mixed tapes.
- "Agreement … for finite arities below SVO" is too strong. A-R2323 *locates* the indices: it says which epsilon numbers carry a given lower bound for μ. Agreement of the functions is proved through φ(1,0,0,0,0) and at special places, not at all indices below SVO.
- "Native rows" can be misread. Here it means the two rows of pure R₂, not the rows of E and I.

## 2. Source, target, operation

Notation: A is the order type of the least maxima of patterns without a marked point (`canonicalAnswer 2`), C the core of R₂ (`coreBound`); A = C. BHO is the Bachmann–Howard ordinal, equal to `nativeChainIndex 1`.

- **Source.** The class of all presentations R of the two rows ≤₁, ≤₂ of pure R₂ (`presents (· ≤ 2) false R`; no addition, no moving maps), cut into the ≤₁-components below C, with the finite pure patterns of order 2 as patterns. For an index α < A: κ_α is the least point of the α-th component (`kappaVal`), its wall is the last point (`lhVal`), ν enumerates the ≤₂-minimal multiples of κ_α in the component (`nuVal`), and μ_α is the index of the last of them (`muVal`).
- **Target.** G. Wilken, *Pure Σ₂-elementarity beyond the core* (2021, arXiv 1710.01870v5): the notations by collapsing functions ϑ below 1^∞, the function μ of Definition 3.6 (`muBase`), κ and ν of Definition 3.37 and its extension, and the values o(α) of tracking chains (Definition 3.76). In Lean these are `fixedOps.kappa`, `fixedOps.nu`, `trackingPair`. They are *repaired* versions: our files report that Lemma 3.29(3), parts of Theorem 3.36 and a clause of Lemma 3.80(7b) fail as printed (A-R1177, 1203, 1395) [as filed]. I did not check these reports against the paper.
- **Operation.** The index functions: κ, μ, ν and the wall, computed on names of α, are to give the component of R₂ with index α. In Lean, at an epsilon number a, this is `Agreement R a`: the same κ_a, the same μ_a, the same ν for all indices up to μ_a, the same wall.

*Not the same operation, and stronger:* the tracking chain of every single ordinal with its ≤₁- and ≤₂-predecessors (Theorem 4.2 of the paper), and the least copy of a pattern with its notation (Wilken 2018, Theorem 4.3, Corollaries 4.8 and 4.9). `Agreement` says where the components and their ν-points lie, not what happens between these points.

## 3. What is proved

All rows are [as filed] and for every presentation R of pure R₂, without a large cardinal.

| Statement | Range | Note | In DETAILS? |
|---|---|---|---|
| 1^∞ = C = A = O (Buchholz) = rank of BO; every chain index is its Wilken level | whole core, as order types | A-R1805, 1816, 1819 | only as HEIGHT |
| κ and wall agree at all a, `Agreement` at all epsilon a (`through_next_arity_vertex`) | a ≤ φ(1,0,0,0,0) | A-R2294, 2296 | yes |
| a is a value of φ(k,…,δ,·) iff μ_a has the lower bound that belongs to these places (`finite_arity_native_phase_iff`); a is a value of φ(1,0,…,0,·) with n zeros iff ω^(aⁿ) ≤ μ_a, for n ≥ 2 (`svoStep_native_iff`) | a ≤ BHO; k > 0, at least one further coefficient, all coefficients and δ below a; for the second part a epsilon | A-R2317, 2323 | yes, but called agreement |
| Agreement at all a < b follows from exact walls at the limit epsilon numbers above ε₀ and below b | b ≤ BHO | A-R2131 | no |
| At epsilon a: κ_a = a, the arithmetic μ is at most the native one, ν agrees up to it; the two μ are equal iff the walls differ by less than a | a < BHO | A-R1920 | no |
| Full comparison at every successor epsilon number | below BHO, and the finite next-epsilon orbit of BHO | A-R1880, 1919, 2033 | no |
| κ, μ and wall agree at BHO itself | one point | A-R1919 | no |
| The arithmetic μ is at most the native μ at every tower index | cofinal in A | A-R1918 | no |
| Successor epsilon numbers below C: μ = ω on both sides, and agreement of κ, of ν, of the walls and of the ≤₂-reach are equivalent | below C | A-R2033 | no |

*In the literature.* Carlson and Wilken, *Tracking chains of Σ₂-elementarity* (APAL 163, 2012), Theorem 7.9, describe the ≤ᵢ-predecessors below 1^∞ by tracking chains; Wilken 2018, Corollary 4.10, gets Core(R₂) = 1^∞ from it; Wilken 2021, Theorem 4.2, extends this to all ordinals and says that it corrects a flaw in the proof of the 2012 theorem *(source; statements read, proofs not checked)*.

## 4. What is missing

| Missing for the bridge | State | Open in the literature? |
|---|---|---|
| 1. `Agreement` between φ(1,0,0,0,0) and SVO | pieces are there, not put together (section 5) | no: covered by the published theorem |
| 2. From SVO to BHO: infinitely many places | only lower bounds and special points | no, as 1 |
| 3. From BHO to C: κ_a = a is no longer general, components are relative to earlier ones | lower bounds at tower indices; successor epsilon numbers reduced to κ | no, as 1 |
| 4. Every single ordinal: tracking chain and predecessors, Theorem 4.2 | in Lean one worked example at ε_ω (A-R1237 to 1243); order isomorphism with chains not assembled | no, but the printed lemmas need the repairs |
| 5. A program from names to κ, μ, ν, wall | our Lean versions are defined on ordinals by well-founded recursion, no computability theorem; none of the `Wilken2021*` and `DotWilken*` files mentions `Computable` or `Primrec` | 2018 states an elementary recursive notation system by patterns |
| 6. A theorem about least copies: from a pattern to its notation | not started on the arithmetic side | no: Wilken 2018, Theorem 4.3 |
| 7. A user | none (below) | – |

*Who might use it, and why not.*
- **Higher rows.** Wilken's result on R₃ uses R₂ up to υ_(ω²+2), far beyond C. Items 1 to 6 all stay inside the core. The target is parked and waits for a moving consumer.
- **Additive base.** One theorem there has a result of Wilken as hypothesis (`first_pair_of_baseChanges`, A-R1098). It is another result (2007, base change for rows with addition), not this bridge.
- **Track A.** Pure patterns of order 2 cannot have the common laws with arrows that preserve R₁ (`core_no_laws`); other notations for the same patterns do not change that.
- **Proof use, strength.** The heights in Carlson's calculus use the BO codes, which have a primitive recursive order (A-R1904, 1924).
- **Mixed, Qi tapes, one measure.** I found no open target there that asks for κ or μ of R₂. Two modules on BO codes import finished lemmas of the series (`BOPathBounds`, `BOPathCalibrateRegion`); they need nothing further.
- **E and I.** If "native rows" were read as the rows of E and I, source and least copies need CLOSURE at once: blocked rows 4 to 6. I stopped there. For pure R₂ none of the rows 1 to 23 is needed.

## 5. One first theorem, if the line is wanted

**Claim.** For every presentation R of pure R₂ and every a < SVO, κ and the wall agree, and `Agreement R a` holds at every epsilon a: `CompleteBelow R smallVeblenOrdinal`.

- *Use:* none in the programme. It would make the sentence in DETAILS true as it stands, replace the calculations for one number of places after another, and leave SVO to BHO as the next gap.
- *Why it looks reachable [hand]:* SVO is the supremum of `svoStep n`, so nothing is needed at the limit. By `assemble` only epsilon a are needed, with exact walls below a given. If μ_a is small, the step is there for all a < BHO (`all_lower_arity_wall_step`). Otherwise a lies below some `svoStep n`, so `svoStep_native_iff` bounds μ_a, and a has a largest finite list of coefficients. For such a list the arithmetic μ is known for all lengths (`finite_arity_veblen_wilken_mu`), the native lower bound too (`native_finite_arity_veblen_lower`), and so is the last block of the component (`list_terminal_at_grid`).
- *What has to be written:* for lists of any length what `DotWilkenQuartExact*` does for four places: the exact native μ and wall when a is not a fixed point of its last place; the arithmetic wall as a sum over the places; the reduction of wall agreement to two smaller arguments; and that the largest list exists.
- *First step:* the analogue of `quart_agreement_iff_residuals` for a list. It is the test: if the two remainders have the same form for all lengths, the rest is assembly.
- *Estimate:* the seven modules for four places have 1176 lines. For lists I expect 1500 to 2500 lines and a chance of about 70 %. The risk is the native upper bound for a list whose last coefficient is a limit.

## 6. Recommendation

Keep WILKEN-BRIDGE at lowest priority, correct the entry, and take it up only if a target needs values of κ or μ. The place of such a target would decide which of the items 1 to 6 comes first. The decision is the user's: decision 4 allows the line when nothing else is left, and by that the theorem of section 5 is free.

## 7. Checks and limits

Read in Lean: the statements of `through_next_arity_vertex`, `finite_arity_native_phase_iff`, `svoStep_native_iff`, `Agreement`, `CompleteBelow`, `assemble`, `quart_agreement_iff_residuals`, `finite_arity_veblen_wilken_mu`, `native_finite_arity_veblen_lower`. Not done: a build, an audit of the older modules, a comparison of the repaired definitions with the paper line by line, a search for corrections by the author, a literature search. About 100 notes mention Wilken; I read the titles of the series and some thirty of the notes. Messages between agents were not used.

Suggested texts: `scratch/corr.py`.
