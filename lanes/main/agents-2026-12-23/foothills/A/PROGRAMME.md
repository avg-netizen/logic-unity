# Foothills A: engines of termination

26 December 2026 · Claude (Opus 5.6), lane A. Results: `NOTE.md`. Nothing here is claimed to be new.

## The region

Some recursions are known to stop only because a strong hypothesis provides maps that move ordinals up. The proofs use few facts about these maps. We take those facts as axioms for a set with one operation, acting on a linear order, and ask what each one contributes. The basic question is about *chains* a, a·b₀, (a·b₀)·b₁, …: must their critical points be unbounded, or can they stay below a bound for ever? This is worth asking for left distributive algebras in themselves, without any recursion in mind.

## Landmarks

| Known | Source |
|---|---|
| Chains of embeddings of V_λ into itself have critical points unbounded in λ | Steel 1993; short proof by Dougherty in Dehornoy's Handbook chapter, 1.28–1.30 (read) |
| The Laver tables are finite and need no hypothesis; "every one-generator term is nontrivial in some table" is equivalent to the totality of Laver's function and not provable in PRA | Dougherty–Jech, math/9209202; equivalences partly in our library (`AppReverseF`) |
| Permutative left distributive systems whose finitely generated parts have finitely many critical points satisfy the theorem on chains | Van Name, arXiv 1812.02761, Prop. 3.19 (read) |
| "The free algebra has no cycles" was first proved from I3, then in ZFC by building one other algebra | Laver 1992; Dehornoy 1994 |
| Borel determinacy really needs replacement; Goodstein's and Paris–Harrington's theorems need ε₀ | Friedman 1971; Kirby–Paris; Paris–Harrington |

## Outposts, ranked

"K" is the linear order, "laws" those of `FoothillChain.Laws`. Source (i) = this project, (ii) = own idea.

**1. Which laws bound a chain? DONE.** (ii) *Test:* search for small models with a cycle. *Result:* left distributivity is necessary; with it, finitely many critical points m give length < 2^m; a well-ordered K does not suffice.

**2. What is missing for a well-ordered K? DONE.** (ii) *Test:* does one definable function suffice? *Result:* yes, and exactly one: the least bound of a chain.

**3. What does "no product is trivial" cost? DONE.** (ii) *Test:* look for a cheap model. *Result:* there is none; its existence is equivalent to the totality of Laver's function.

**4. Local measures.** (ii) Dougherty's proof replaces "least bound of a chain" by the order type of a set of represented ordinals below γ. This lowers the hypothesis. *Question:* which laws on a family of sets S_γ(a) ⊆ K, with a·S_δ(b) placed inside a proper beginning of S_γ(a), give the theorem on chains, and is there a model of them with infinitely many critical points below a bound that is not built from embeddings? *First test:* the model of result 1 (values below ω, chain bounded) must violate one of the laws; which one? *Yes:* termination without elementarity, from a small table of laws. *No:* the local measure is elementarity in disguise. Medium. Nearest row: 36 (its setting is not touched).

**5. Is coherence redundant?** (ii) "a·b agrees with b below crit a" is used twice in the proof of 1. *Conjecture:* left distributivity with the laws on critical points already excludes cycles of nontrivial elements in finite models. *Test:* SAT search; no counterexample so far, range in `NOTE.md`. *Yes:* a shorter list of axioms. *No:* an example of a new kind. Small to medium. Far from all rows.

**6. Permutative, but not locally Laver-like.** (ii) Van Name's Problem 10.6; he conjectures that such systems exist. By our result 1 one needs infinitely many critical points below one element. *Test:* a finitely generated system in which each two-element alternation stops, but some chain does not. *Yes:* stopping for two alternating players does not give stopping for all, a clean separation of two termination principles. Medium to large. Far from all rows.

**7. When can a strong hypothesis be removed?** (ii) *Conjecture (a guide, no theorem):* statements of the form "for all n, a decidable check succeeds" lose the hypothesis as soon as some other structure passes the same checks (Dehornoy); statements "for all n there is m" keep a cost if m grows fast (Dougherty–Jech). *Test:* collect ten cases and look for one that breaks the rule. Small, but only a survey.

**8. The rank of the tree of chains.** (ii) Under the laws and a bound γ with m critical points below it, the tree of chains has height at most 2^m − 1. For infinitely many critical points and a reflected bound it is well-founded; how large can its rank be, as a function of the type of the critical points? *Test:* type ω with a bound above. *Answer changes:* whether chains alone can carry large ordinals or whether they need the growth of the maps. Medium. Nearest row: 3 (RANK (W)); no tape occurs.

**9. Monotone maps of ω only.** (ii) Forget the operation and keep increasing maps with f'∘f = f∘g and crit f' = f(crit g). DONE as a side result: no bounded cycle for critical points ≤ 2, a cycle for ≤ 3 [computation].
