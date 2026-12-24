# Two measures: a specification to decide with

23 December 2026. For decision 6. Nothing is started: no Lean, no new theorem. Grades as in `ROADMAP.md`; [hand] marks my own short arguments, which nobody has checked. Sources S, M, B: section 7.

**Recommendation: allow one trial, the first theorem of section 4, and decide again after it. Do not start the comparison theorem now.**

## 1. What two measures would add, in plain words

With one measure on κ there is one thing to do: take the ultrapower, again and again. An iterate is known once we know how often. So our finite patterns on the critical points see only the order of the steps (`iter_copy`, `lanes/main/agents-2026-12-23/mover-maps/NOTE.md`) [Lean].

With two measures U₀ and U₁ on κ, where U₀ is itself an element of the ultrapower by U₁, three things are new:

1. **A choice at each step.** An iteration is a word in 0 and 1. The two orders 01 and 10 are different iterations.
2. **A measure with a name.** U₁ knows U₀ through a function w: for almost every ξ < κ, w(ξ) is a measure on ξ, and together these make up U₀.
3. **A real comparison.** Two structures can disagree at many places. One looks for the first disagreement, applies the measures there, and repeats.

**Which component needs it** (`I1-PROGRAMME.md`, section 4):
- *Component 1*, patterns for each regime: for measurable cardinals beyond L[U] and for o(κ) it says "no formalism built here yet". Two measures are the smallest case.
- *Component 7*, iteration and comparison: item 3 above.
- *Component 11*, link to inner model theory: only a first contact.

**What it would not add:**
- It finishes no level. The language of section 2.5 adds one label to each critical point. Every test with ground sets on critical points depends only on the order and the labels [hand; compare source S, Exercise 13]. So on critical points alone the calculus is that of finite two-coloured orders, which is easy. More can come only from other points, as with sums.
- In the language of order and the facts of our image system, two measures add nothing at all: increasing tuples of critical points satisfy the same formulas whichever measures were used (`seeds_type`) [Lean].
- Nothing on strong or Woodin cardinals, extenders, fine structure, I3 or Track A, and no use in a proof.
- I found nothing in the programme that waits for it today.

## 2. Definitions

### 2.1 Coherent sequence, from the sources

Source S, Definition 3.2 (p. 11). A coherent sequence of nufs (normal ultrafilters) is a function U with dom(U) ⊆ Ord × Ord such that
> (1) (κ,β) ∈ dom(U) ⟹ U(κ,β) is a nuf on κ; (2) (κ,β) ∈ dom(U) ∧ γ < β ⟹ (κ,γ) ∈ dom(U); (3) Letting o^U(κ) = sup{β | (κ,β) ∈ dom(U)}, and i : V → Ult(V, U(κ,β)), we have o^{i(U)}(κ) = β, and i(U)(κ,γ) = U(κ,γ), for all γ < β.

Source M (p. 109) has the same property for its models: "if i : K → Ult(K, U(α,β)) then o^{i(U)}(α) = β and i(U)(α,β′) = U(α,β′) for all β′ < β", with o(α) the "least ordinal β such that U(α,β) is undefined". We take this o. The "sup" printed in S would give 0 for a single measure and does not fit its own clause (3).

### 2.2 Coherent pair (proposed)

The sequence has two measures at κ and at most one at each ξ < κ. Let A be a class of triples (ξ, β, X). Write A(ξ,β) = {X : (ξ,β,X) ∈ A}, U₀ = A(κ,0), U₁ = A(κ,1), D = {ξ < κ : A(ξ,0) ≠ ∅}, and w(ξ) = A(ξ,0) for ξ ∈ D. All other A(ξ,β) are empty. **A is a coherent pair on κ at δ** if κ < δ, ω·δ = δ and

- **(C0)** U₀ and U₁ are normal on κ, and w(ξ) is normal on ξ for ξ ∈ D, each for the sets and functions in L_δ[A] (the clauses of `NormalFor`);
- **(C1)** D ∈ U₁, D ∉ U₀, and D ∩ ξ ∉ w(ξ) for ξ ∈ D;
- **(C2)** for X ⊆ κ in L_δ[A]: X ∈ U₀ iff {ξ ∈ D : X ∩ ξ ∈ w(ξ)} ∈ U₁.

(C1) and (C2) are clause (3) for this domain [hand]. They speak only about sets. This matters: S (p. 12) calls it "still open" whether L[U] satisfies "U is a coherent sequence of nufs", since ultrapowers in L[U] and in V can differ. For a pair, (C0)–(C2) pass from all sets to those in L_δ[A] [hand].

**Existence.** If a normal measure U₁ on κ has a normal measure below it in Mitchell's order, a coherent pair exists: take U₀ below U₁ of rank 0, with name w, and let D be the set of ξ at which w(ξ) is a normal measure of rank 0 [hand, from `rank_eq_iff`].

**Open choices.**

| Choice | Options | Recommended |
|---|---|---|
| Which pair | (a) U₀, U₁ on one κ; (b) one measure on each of κ₀ < κ₁ | **(a)**. In (b) coherence says almost nothing, and there are no predecessor names to test |
| Indexing | (a) pairs (κ,β), as in S; (b) one index γ = κ⁺⁺ of L[U↾γ], with partial measures, as in M, Definition 3.24 | **(a)**. It fits our levels; (b) needs fine structure |
| Coherence tested in | (a) the level; (b) V | **(a)**; (b) implies it for pairs [hand] |
| Lengths | (a) ω·δ = δ; (b) all limits δ > κ, as now for one measure (`all-lengths`, not audited) | **(a)** first; (b) when that lane has a second reader |

### 2.3 The structure

L_δ[A], and M = (L_δ[A], ∈, A) with one predicate. Our definition of the levels allows any class of sets as predicate, so it applies to triples **without change**.

### 2.4 Two-step iterations and allowed maps

**Step:** the ultrapower of a structure by a section A(ξ,β) of its own current predicate, with the functions in that structure. The rule is in S (p. 6): "you can't just pull the next ultrafilter out of your hat! It has to come from the last model."

**Words.** For a finite or infinite order I with labels ℓ : I → {0,1}, M_(I,ℓ) consists of the functions of M in finitely many coordinates, modulo the product in which coordinate i uses U_{ℓ(i)}, smaller coordinates outermost. κ_i is the class of coordinate i.

**The two orders.**
- *Word 01:* apply U₀, then the image of U₁. The same model arises by applying U₁ first and then U₀, which by (C2) is the section at (κ,0) of the new predicate. For full models this is known; source B (pp. 11–12) writes j_{α,β} for both routes and for the ultrapower by U_α × U_β.
- *Word 10:* apply U₁, then the image of U₀. The other route is not allowed: U₁ is no element of the ultrapower by U₀, because Mitchell's order is well-founded (S, Lemma 3.1).

**Allowed maps:**
- *for the calculus:* M_(I,ℓ) → M_(J,ℓ′) for a strictly increasing σ : I → J that keeps labels;
- *for comparison:* iterations by steps with strictly increasing critical points (as in M, Definition 3.30), where at one stage only one side may move.

**Excluded:** ultrapowers by a measure that is not a section of the current predicate, and maps that change labels. The map from the U₁-ultrapower into word 01 is allowed in the calculus, but it is no comparison step: its critical point is κ again.

### 2.5 The finite language

- **Points:** critical points κ_i. **Relations:** order, and the mark "x ∈ D". By (C1) the mark *is* the label, so labels are not extra data.
- **Ground parameters:** a finite list of sets and relations on κ in the level, each with a computable rule.
- **Tests:** the expressions built from the list by complement, intersection and pullback along w: from X form {ξ ∈ D : X ∩ ξ ∈ w(ξ)}. This is `TestExpr` of A-R1495 [Lean], with one name w.
- **Predecessor test:** for i < j with labels 0, 1, neighbours in I, and a ground relation G: does (κ_i, κ_j) satisfy G?

The last test has two answers, one for each route:

> **(E)** {y : {z : (y,z) ∈ G} ∈ U₁} ∈ U₀ iff {z ∈ D : {y < z : (y,z) ∈ G} ∈ w(z)} ∈ U₁.

**The commuting square** of the roadmap row says: both routes to word 01 give the same model, with the same images of ground parameters, and (E) holds. Parameters may use coordinates below i or from j on. With coordinates between i and j the test changes: G = "y < x", x between, is true at κ_i, but {y : y < x} is in no measure w(z) [hand].

## 3. What carries over from one measure

Families of modules `RoadCrossRootMainCoit*`. Verdicts from the statements and a text search, not from trying.

| Part | Verdict | Why |
|---|---|---|
| Levels, truth, definability (`Lev`, most of `Sig`, `Tru`) | as it is | any predicate allowed |
| Product quantifier (`PartFilter`; `MixedIter`, `MixedIterUlt`) | as it is | already a filter or measure for each index |
| Normality (`LitNormal`, `LitClub`) | with changes | for each section; about 45 lines assume that the predicate consists of subsets of κ |
| Functions, choice, Łoś for bounded formulas (`Step`, `Lit`, `Dir`, `Cld`) | with changes | the ultrafilter becomes a section of the predicate, no longer the predicate |
| Iterate is a level (`CldIter`) | with changes | for words; (C0)–(C2) must pass to the iterate |
| Stages of stages (`StageAdd`, `CldStage`) | with changes | the tail keeps its labels; new: the square |
| Well-foundedness for words | with changes | the argument from countable completeness (`LitWf`); for full measures with labels it is in `MixedIterUlt` [Lean] |
| **Iterations with measures w(ξ) and their images** | **new** | the measure at a stage depends on the stage; no fixed product describes this |
| **Comparison** | **new**, end as it is | for one measure every long iterate has the club filter as measure; here one needs the first disagreement. An abstract system of this kind ends (`coiter_terminates_lt_theta`) [Lean]; whether one-sided steps fit it must be checked |
| Uniqueness from κ⁺ on | false as stated | leave one point out of D: again a coherent pair, with another predicate [hand] |
| Small levels, disagreement below κ⁺ | with changes, not needed first | examples |
| Names, rank (`Meas*`, A-R1495, A-R1610) | as it is | for measures on all subsets |

**Where well-foundedness enters.** For words it follows if U₀ and U₁ are countably complete. In a comparison it is needed for *all* iterations by steps. For models of ZFC⁻ in which every measure used is ω-complete in V, S proves it (Theorem 2.3, p. 5). Our levels need not satisfy ZFC⁻; there it stays a hypothesis, as now.

**Where the order of use enters.** In a comparison the critical points must increase. S (p. 15): "This is the crucial use of coherence! By coherence, M_{α+1} and N_{α+1} agree on all measures with crit ≤ α, and this agreement will never be disturbed later."

## 4. Two theorems

**Theorem 1 (the square).** Let A be a coherent pair on κ at δ, M = (L_δ[A], ∈, A), and let i₀ : M → M₀, i₁ : M → M₁ be the ultrapowers by U₀, U₁ with the functions in M. Then:
1. for X ⊆ κ in M, X is in the section of the predicate of M₁ at (κ,0) iff X ∈ U₀, where κ is the class of the identity;
2. there are N, k₀ : M₀ → N and k₁ : M₁ → N with k₀∘i₀ = k₁∘i₁, where k₀ is the ultrapower of M₀ by the image of U₁, with functions in M₀, and k₁ that of M₁ by its section at (κ,0), with functions in M₁;
3. (E) holds for every G ⊆ κ × κ in M, and both sides say that N satisfies G at the two critical points;
4. if N is well-founded, it is a level L_δ′[A′] with ω·δ′ = δ′, and A′ is a coherent pair on the image of κ at δ′.

*Settled by* a proof, or by a coherent pair with a G for which (E) fails, or an N whose predicate is not coherent. The second refutes the language or the definition. I expect a proof: (E) follows from (C2) for {y : {z : (y,z) ∈ G} ∈ U₁} and normality of U₁ [hand]. The work is in parts 2 and 4.

**Theorem 2 (comparison).** Let A, A′ be coherent pairs on κ, κ′ at δ, δ′, and suppose that all iterations of their structures by steps are well-founded. Let θ be regular, uncountable and above |δ|, |δ′|. Then there are iterations of the two structures by steps, of length below θ and with strictly increasing critical points, such that one last structure is isomorphic to an initial part of the other.

This is S, Lemma 3.6 (p. 13), for levels in place of models of ZFC⁻. Its key step: *after the step at the first disagreement (ξ,β), both sides have the same sections at all (ζ,γ) with ζ ≤ ξ.*

*Settled by* a proof, or by two such pairs for which the process does not end. **This is the test of the specification:** the key step fails without (C2). Let two structures agree up to a first disagreement U₁ ≠ U₁′ at (κ,1), and let w name U₀ for U₁ but another measure for U₁′. After the step they differ at κ again [hand]. If the key step fails *with* (C0)–(C2), the definition in 2.2 is wrong for levels.

## 5. Size

The comparison theorem for one measure with ω·δ = δ (`CldTheta`) rests on 123 modules `Coit*`, about 35,000 lines. Of these, 52 with 15,500 lines do not mention a normal measure and should mostly serve unchanged. The other 71, about 19,700 lines, include older routes that a new proof would not repeat.

- **Theorem 1:** no new method. Hard steps: Łoś's theorem with the measure as a section; part 4. It is some part of the 19,700 lines; I cannot say how much.
- **Theorem 2:** at least the size of the one-measure comparison. Hard steps: iterations whose measure depends on the stage; first disagreement for predicates; the key step; well-foundedness of examples.
- **A calculus on words:** small on critical points alone; with sums comparable to `clos`.

## 6. Questions to the user

1. **Do we start?** (a) no; (b) Theorem 1 only, then a new decision; (c) everything up to comparison. *Recommended: (b).* It can refute the language and commits to nothing. (a) is also reasonable, since nothing waits for the result.
2. **Which pair?** (a) two measures on one κ, the smaller one named by the larger; (b) one measure on each of two cardinals. *Recommended: (a).*
3. **If Theorem 1 holds, what is next?** (a) a finite calculus with labels and sums; (b) comparison. *Recommended: (a).* It serves the completion test and is smaller; (b) serves component 7.

## 7. Sources and what was read

- **S:** J. Steel, *An Introduction to Iterated Ultrapowers*, lecture notes (CMU, 2015). Read: lectures 1–3, pp. 1–16. Quotations in our notation, misprints corrected.
- **M:** W. J. Mitchell, *The Covering Lemma*, a chapter for the Handbook of Set Theory, author's copy. Read: Definitions 3.24 and 3.30 (pp. 79, 82–83) and pp. 109–114; the rest only searched.
- **B:** O. Ben-Neria, *The structure of the Mitchell order – I*, arXiv 1408.3613, pp. 11–12 only.
- S and M are copies from the Internet Archive; the original sites did not answer. **Not opened:** Mitchell's paper of 1974, from which S takes the notion, and his chapter *Beginning Inner Model Theory*. Compare them before any work starts.
