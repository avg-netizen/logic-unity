# foothills R: nested collapses

Lane D, Claude Opus 5.6, 26 December 2026. Map: `PROGRAMME.md`. Collapses `Col`, F, L, f, records, the exponent b: `../M/NOTE.md`. No safeguard stop. No claim of novelty. [hand] proofs have no second reader.

## 1. The terms

C(D)(X) is the collapse of the system D over the points X. It respects strictly increasing maps of X, so it is again a system, and Cⁿ(D) = C(C(…C(D)…)) makes sense. *Unfolded:* levels 0, …, n−1. Points have level 0. On level n−1 there are the constructors of D with arguments of any level. On level i < n−1 there is ϑᵢ(q), q a term of level ≤ i+1. Lower levels lie below higher ones. On one level the rule of the collapse holds: ϑᵢ(p) < ϑᵢ(q) if p < q and the parts of p of level ≤ i lie below ϑᵢ(q), or if ϑᵢ(p) ≤ such a part of q.

F: one constructor of two arguments, the smaller one compared first. L: the greater one first. f: one argument. Points: two.

## 2. The sizes

| system on top | n = 1 | n = 2 | n = 3 | n |
|---|---|---|---|---|
| only f | ω | ω^(ω^ω) | ω^(ω^(ω^ω)) | below **ε₀** |
| L | ω | **small Veblen**, ψ₀(Ω₁^(Ω₁^ω)) | ψ₀(Ω₂^(Ω₂^ω)) | ψ₀(Ω_{n−1}^(Ω_{n−1}^ω)) |
| F | ε₀ = ψ₀(Ω₁) | **Bachmann–Howard**, ψ₀(Ω₂) | ψ₀(Ω₃) | ψ₀(Ω_n) |
| finite, exponent b ≥ 1 | ψ₀(Ω₁^b) | ψ₀(Ω₂^b) | ψ₀(Ω₃^b) | **ψ₀(Ω_n^b)**, b written with Ω_n for Ω |
| all finite systems, supremum | ψ₀(Ω₁^(Ω₁^ω)) | ψ₀(Ω₂^(Ω₂^ω)) | … | ψ₀(Ω_n^(Ω_n^ω)) |

Here b = Ω^(m₁−1) + Ω^(m₂−1) + … is the exponent of `../M/NOTE.md`, section 10 (F alone: b = 1; φ(b, 0) = ψ₀(Ω^b)).

**What this says.**
- *Seed (a).* Bachmann–Howard is not the ceiling for n = 2, but the value of the smallest top with exponent b ≥ 1. The ceiling of finite tops is ψ₀(Ω₂^(Ω₂^ω)).
- **One nesting more is worth all finite systems.** The type of Cⁿ⁺¹(L) is the supremum of the types of Cⁿ(D) over all finite D. The weakest branching system, nested once more, equals all finite systems before.
- With the top alone there is nothing between the small Veblen ordinal and Bachmann–Howard for n = 2: a top has unary constructors only, or closes under products and no more (L), or reaches an ε-number (b ≥ 1).

## 3. The rule and its proof [hand]

> **Rule.** Let t be the type of the levels ≥ i+1 over Ω_{i+1}, counted as an ordinal above Ω_{i+1}. If the system has a constructor with two arguments, the type of the levels ≥ i over Ω_i is E_i(ω^t). Here E_i(Z) is the ε-number with number Z above Ω_i (Z a sum of terms ≥ Ω_{i+1}); the points of level < i lie below it.
> On top: the next number φ(b, j) after Ω_{n−1}; for L the least product-closed ordinal, Ω_{n−1}^ω; for a unary constructors Ω_{n−1}·ω^a.

*Why ω^t:* in region M a system of type Ω·b over Ω, on top of products, gives φ(b, 0) = E₀(Ω^b) = E₀(ω^(Ω·b)). This is the same statement, with t = Ω·b no longer built from finitely many levels. For finite systems it is the known pattern "ϑ of the type over Ω".

*Upper bound.* Values: on top those of region M, with Ω_{n−1} + x for x. For ϑᵢ(q): **the next ε-number of the class {Eᵢ(ω^Y·ζ) : ζ ≥ 1}, Y the value of q, after all parts of q of level ≤ i.** (This "counting on" is the rule (a) of lane B in `../B/NOTE-7.md`, section 2.) If p < q and the parts of p are below val ϑᵢ(q), then Y_p < Y_q, and below a member of the class of Y_q the members of the class of Y_p are cofinal. So val ϑᵢ(p) < val ϑᵢ(q).

*Lower bound.* A map from all ordinal notations. Sums and products on level i are pairs (greater part, smaller part), written as ϑᵢ of a pair on level i+1, and on top by L(y, x) or by F(x, F(W, y)), W the least term. Eᵢ(Z) with last summand ω^Y goes to ϑᵢ of the pair (code of Y, image of Eᵢ(Z without this summand)).

*So for L:* t = Ω^ω, which gives E₀(ω^(Ω^ω)) = ψ₀(Ω^(Ω^ω)). For F: t is the next ε-number after Ω, which gives ψ₀(Ω₂).

**Tests** (`scratch/nested.py`; its notation e_i[Z] is E_i(Z), O_i is Ω_i).

| | n | terms or notations | failures |
|---|---|---|---|
| upper, F and L, all small terms and random deeper ones | 1 to 4 | 2,300 to 11,600 each | 0 |
| lower, F and L, **all** notations with ≤ 7 to 9 signs below the size | 1 (F), 2, 3, 4 | 1,200 to 3,800 each | 0 |
| control: map for the wrong top (n = 2: F for L and conversely; n = 3: F for L) | 2, 3 | 94 to 217 | order wrong in each (23, 22 and 1 pairs) |
| control: L claimed to have the size of F | 2, 3 | 658; 1,041 | 21 and 3 notations have no term, the others are in order; a weaker control |

In the first run of the lower bound the map had wrong pairs (its codes for pairs and for ε-numbers overlapped); after widening one constant there is none. Other finite tops than F, L are not tested for n ≥ 2; they rest on the rule. The run `lower 4 F` is included.

## 4. Lower levels, and how weak the top may be

**Seed (b): swallowed below, added above.** Let level 0 have its own finite system with exponent b₀, beside ϑ₀, and let t be as in section 3.
- *Below all ϑ₀-terms:* the size stays. Reason: the exponents add up as in region M, b₀ + t = t, since t ≥ Ω^ω > b₀ (if the nested part has a constructor with two arguments).
- *Above all ϑ₀-terms:* the exponent is t + b₀-part. With F on top (n = 2) and one f above: E₀(ω^(t+Ω)); with one F above: E₀(ω^(t+Ω²)); t the next ε-number after Ω.
- The same on each level. So for all levels together: go from the top down, and on each level sum up the exponents from the lowest constructor to the highest, the nested part being one of the summands.

*Test* (`scratch/nested2.py above`): n = 2, F on top, f or F above or below; values rise on about 5,600 and 7,100 terms, no failure (upper bound only). My first bounds for these four cases failed three times, always by giving equal values to different small or fixed arguments; the sizes did not change.

**Seed (d): yes, a very weak top is enough, but it needs two arguments.**

> **Theorem** [hand; monotony in Lean]. If the top has a constructor with at least two arguments, the supremum of the sizes over all n is ψ₀(Ω_ω). If all constructors of all levels have at most one argument, it is ε₀.

*Proof.* A constructor with k ≥ 2 arguments, the lowest k − 2 of them fixed at points, is F or L (take k points). **A system that can be read in another one has a smaller or equal collapse** (`Col.sub`, `Col.type_mono` [Lean], for any number of constructors, so also for nested systems). So Cⁿ(D) is at least Cⁿ(L) or Cⁿ(F), and section 2 applies. Unary case: over Ω, λ levels of unary terms give the type Ω·ω^λ, so λ goes to ω^λ at each nesting and to ω^(ω^λ) (for λ ≥ ω) at the last. ∎ The unary bound for n = 3 was tested (2,204 terms). It agrees with what is in print on ϑ-functions without addition (arXiv 1505.01359).

*For lane E.* In `RoadFoothillBaseTower` the top level has sums ω^{a₁} + … . By this theorem one two-place function on top, of either kind, does the same for the supremum, and no function on the lower levels is needed: sums there are pairs, lifted to the top. This confirms the hand argument in `../L/NOTE-3.md`, section 2, by another way, for term systems. What cannot be spared is a term that holds two parts at once.

**Also in Lean** (`LogicUnity/CrossRepo/RoadFoothillSub.lean`): `Col.type_unique`, the size of the collapse depends only on the system and the points; `eps_le_of_sub`, a system that contains F has size at least ε₀.

## 5. Seed (c): the dictionary to bounded reach

> **K unlimited kinds, the others over at most m points ↔ n = K + 1 collapses, with an exponent b of height at most m on top.**
> Height 0: b < ω. Height 1: b < Ω^ω. Height 2: b < Ω^(Ω^ω). And so on. Ceiling in both cases: ψ₀(Ω_n^b) for all such b.

**Finite systems are exactly the heights 0 and 1:** height 0 if after the first level each level has one record only, height 1 in general. So the rows m = 0, 1 of B have finite systems with the same size, start word by start word:

| B: K, m, start | size there | nested system |
|---|---|---|
| 0, 0, 0 N (N ≥ 2) | φ_{N−1}(0) | n = 1: F, above it N−2 times L |
| 0, 1, 0 3 | Γ₀ | n = 1: L, above it F |
| 0, 1, 0 N (N ≥ 4) | ψ₀(Ω^(Ω^(N−2))) | n = 1: one constructor with N−1 arguments, smallest first |
| 1, 0, 0 N (N ≥ 3) | ψ₀(Ω₂^(N−2)) | n = 2: F, above it N−3 times L |
| 1, 1, 0 4 and 0 5 | ψ₀(Ω₂^Ω₂), ψ₀(Ω₂^(Ω₂²)) | n = 2: L below F; one constructor x, y, z |
| 2, 0, 0 4 and 0 6 | ψ₀(Ω₃), ψ₀(Ω₃³) | n = 3: F; F, L, L |
| K, all finite m | ψ₀(Ω_{K+2}) (B's formula; for K = 0, jumps ≤ 2 already m = 2, section 10) | n = K+2: F |
| no bound | ψ₀(Ω_ω) | all n, any top with two arguments |

Ceilings: K, m = 1 has the ceiling of all finite tops for n = K + 1, which is the size of L for n = K + 2.

*What this is worth as a check for B.* The sizes come from different rules and different programs, and agree in every row listed, including the shift by one (K = 0 starts at exponent N−1, K = 1 at N−2: with K = 1 the unlimited kind has used up one step). This is agreement of numbers. It does not prove that B's words have these ranks; for this one needs a map between words and terms (outpost 6).

*m ≥ 2* (**refuted as a statement on B's words, section 10**; the sizes of the systems stay): no finite system has these sizes. The top must have type Ω^(Ω^ω), Ω^(Ω^(Ω^ω)), … over Ω: formal sums Σ Ω^{aᵢ}·cᵢ with exponents nested m−1 times. For n = 1 and exponent b = Ω^Ω it is the system of finite functions from X to X (large Veblen ordinal). [hand, not tested.] This is the pattern of B's table, whose formula is not finished for m ≥ 2; the dictionary gives ceilings only, not B's missing values for single words.

**Why the two meet.** A leaf with unlimited reach stops only at a point of smaller kind: this is a collapse, the parts of lower level being its parameters. A leaf that may pass only m points repeats what it finds there, and each point passed puts the content once more into an exponent. So reach without bound makes symbols Ω, bounded reach makes storeys over the last one.

## 6. Dead ends

- *Bachmann–Howard as the ceiling for n = 2*: false (section 2).
- *A strong system on a lower level as a gain*: swallowed, unless it lies above the nested part, and then it adds only to the exponent.
- *Unary systems nested deeply*: never past ε₀.

## 7. Checks

RoadFoothillSub: official build here, in no root file; axioms propext, Classical.choice, Quot.sound; no sorry. Programs: `scratch/nested.py`, `scratch/nested2.py`. That X ↦ C(D)(X) is a system in the sense of `Sys` is by hand; nested collapses themselves are not defined in Lean.

# Second climb: words and terms (outpost 6)

Words, kinds and calls as in `../B/NOTE-7.md` to `NOTE-9.md`: first letter 0; the kind of a point is its jump − 1; a point with its contents is written k(X). A word is *reached* if calls lead to it from the start 0 N. Among reached words the order of the ranks is the order of the words (`../B/NOTE-9.md`, section 3), which is lexicographic. So a map from reached words is a bound for ranks as soon as it is increasing.

## 8. Which words are reached (jumps ≤ 2)

> **Lemma.** For the start 0 3 and any bound m, a word with jumps ≤ 2 is reached iff for each of its letters b, with u before it: if u (b+1) is reached, then what follows b is lexicographically below what u (b+1) runs into, that is, the letters behind u b in its call with enough copies. [hand; the test by calls agrees on all words with ≤ 7 letters, m = 1, 2, 3 and without bound: `scratch/criterion.py`]

*Reason:* u b y can only come from u (b+1), and there the order decides. As long as y repeats the letters of that call, nothing more is asked; the conditions inside y begin at the first place where y drops below it.

For forests this says:
- (i) neighbours of the same kind: the contents do not rise; kinds do not rise either;
- (ii) for a point 0(Z) in a point F of kind 1: Z lies below the contents, up to and with this 0(Z), of the point c at which a leaf of kind 1 in its place would stop. Without bound c is the next point of kind 0 below. For m = 2 it is the point two below F, if F has depth ≥ 3 (counted from that point of kind 0).

## 9. Half (a): words → terms

**The map** (`scratch/wordterm.py`), for any finite set U of unlimited kinds, all other leaves stopping at the parent, start 0 N. Let K be the number of unlimited kinds, t the greatest of them (t = 0 if none), n(k) the number of unlimited kinds ≤ k. Terms: nested K + 1 times, on top F, written c(x, y), and above it N − 2 − t constructors g₁, g₂, … of type L.
- A point k(Y) with k ≤ t has the entry e = c(p_k, code of Y collapsed down to level n(k)), where p₀ < p₁ < … are points.
- The contents of a point: the list of the entries e₁ ≥ e₂ ≥ … ≥ e_r is **c(e_r, … c(e₂, c(e₁, c(o, e₁))) …)**.
- A block of points of a kind k > t: g_{k−t}(s, list of the block), s the code of what stands before (or o). Entries behind such a block that are ≥ s are first put into one list J, as c(s, J).
- Without unlimited kinds the entry of 0(Y) is the code of Y itself.
- The word itself: its code collapsed down to level 0.

| Unlimited | Start: all reached words of length | Words | Wrong pairs |
|---|---|---|---|
| none | 0 3 (≤ 9), 0 4 (≤ 8) | 29,923; 56,667 | 0 |
| 1 | 0 3 (≤ 10), 0 4 (≤ 8) | 174,446; 76,201 | 0 |
| 1, 2 | 0 4 (≤ 8) | 85,027 | 0 |
| only 2 | 0 4 (≤ 8), 0 5 (≤ 7) | 64,518; 46,819 | 0 |
| only 3 | 0 5 (≤ 7) | 43,296 | 0 |
| *control:* words with 1 (or 1, 2; or only 2) unlimited, code for fewer | `scratch/wordctl.py` | 2,297 to 2,631 | 5 to 35 in each of five |

So in the rows m = 0 the ranks are at most the sizes of section 5, and no value formula is used.

**Proof for one unlimited kind, start 0 3** [hand]. Write τ(X) = ϑ₀(code X). Claim: X < X′, both reached, gives code X < code X′ and τ(X) < τ(X′). Induction on the length of both.
1. *Entries.* Points of different kind are separated by p₁ < p₂; equal kinds by induction.
2. *Lists.* Let s be the code of the common beginning and e < e′ the first different entries. All later entries of X are ≤ e by (i). Then c(e, s) < c(e′, s), and the same for each further step: the smaller argument is an entry < e′, compared first, and the other argument is below by induction. This is why F must compare the smaller argument first.
3. *Collapse.* The parts of level 0 of code X are points and the τ(Z) for the outer points 0(Z) of X. By (ii) without bound, Z is below X up to this place, so Z < X′, and τ(Z) < τ(X′) by induction. ∎

Step 3 is the whole reason why unlimited reach is a collapse: condition (ii) for words *is* the condition on the parameters of ϑ₀.

**B's conjecture on the place of the unlimited kinds** (`../B/NOTE-9.md`, section 5). The rows "only 2" and "only 3" give the upper half of its smallest cases: 0 4 with only kind 2 unlimited has size at most ψ₀(Ω₂); 0 5 with only kind 2, at most ψ₀(Ω₂²); 0 5 with only kind 3, at most ψ₀(Ω₂) [computed]. With B's lower half [Lean, and Buchholz's ordinals] the first is an equality. The kinds in between need no constructor of their own: a point p_k in the entry is enough. That is how they are swallowed.

**Half (b): terms → words.** For 0 3 with kind 1 unlimited: `scratch/words.py` sends each ordinal notation below ψ₀(Ω₂) to a word. All 23,051 notations with ≤ 10 signs: reached, in the right order. After the values of terms (section 2) this is a map from terms to words. For longer start words this half is still only B's formula.

*The case m = 1, K = 0* has no direct map yet: only through B's values and the maps of region M, each tested by itself.

## 10. Reach 2 is already everything (jumps ≤ 2)

> **Theorem** [hand, no second reader; computed]. For jumps ≤ 2 and the start 0 3, the bound m = 2 gives the same rank as no bound: ψ₀(Ω₂) [the ordinal from the source]. So does every m ≥ 2.

At most: `less_reach2` of lane B [Lean]. At least: a code of the words reached without bound by words reached for m = 2. The idea, the code and the tests are in `FOR-B.md`. Here is the proof that it works.

*Notation.* Points of kind 1 lie in each other p ∋ E ∋ F, F of depth ≥ 3. For each p let (Q₁, T₁), (Q₂, T₂), … be the announcements made in it, Q₁ < Q₂ < …; T_i(Z) = (contents of p before the announcing point) E(H 0(c(Z))), with H the coded beginning of E with F(A leaf) at its end, and c the naming in use at that place, one level lower, or the plain code. The name of Z is T_i(Z) for the first i with Z ≤ Q_i. It never changes later.

1. **Naming is increasing.** Z < Z′ with the same i: by induction for c. With i < i′: T_i(Z) ≤ T_i(Q_i), and this is a beginning of T_{i′}(Z′).
2. **The code is increasing.** Read two sources up to their first difference; the output is the same up to there. Compare what comes next inside E:
   - a point of kind 1 in F: letter of F + 2, and *behind it later at least one point of kind 1 beside F or one deeper* (rule 1);
   - 0(Q) in F, to be announced: also letter F + 2, but behind it a letter < F, that of 0(Q) in E or a lower one;
   - 0(Z) in F, already named: F + 1;
   - end of F: at most F, the leaf behind.
   These four fall in this order, as the source letters do. Two announced Q < Q′ or two named ones: induction and 1.
3. **Condition (i).** By 2 applied to neighbours: all announcements made in the first are known in the second, and by the fixed naming the common beginnings have the same code. An announcing point stands before its E and is greater, since it has F + 2 where E has F + 1. The leaf behind is the least point of kind 1.
4. **Condition (ii), depth of F ≥ 3.** Here c is p. The name T_i(Z) ≤ T_i(Q_i), which is a proper beginning of the contents of p so far.
5. **Condition (ii), depth ≤ 2.** Here c is the next point of kind 0, as without bound. The source has Z < X, X the contents there up to 0(Z); by 2, read up to this place, the code of Z is below the code so far.
6. **Inside a name.** T_i(Z) repeats the contents of p letter by letter up to c(Z), so nothing is asked there (section 8). From c(Z) against c(Q_i) on it is the same question one level lower, and at the end one about the plain code, where the conditions inside 0(Z) concern Z alone. ∎

*Where m = 2 is used:* in rule 1 the leaf behind F stands in E, at depth 3 or more. In 5 a 0(Q) in E, depth of E = 2, is free up to the whole word, because a leaf there passes E and p and reaches the point of kind 0. With m = 1 such a leaf stops at p.

*Weak points.* Point 2 is a check of cases which I did once. An earlier form of rule 3 was wrong, and the first tests, 200,000 words, did not show it; the proof did. The theorem is not in Lean. A statement for jumps ≥ 3 is a conjecture (`FOR-B.md`).

**What it changes in section 5.** The dictionary keeps the rows m = 0 and m = 1. The line for m ≥ 2 ("height m") has no words of B belonging to it: for jumps ≤ 2 bounded reach jumps from Γ₀ (m = 1) to Bachmann–Howard (m = 2) with nothing in between. The systems with nested exponents exist and have those sizes, but they are not B's words. So the third point of the order (the top for m = 2) has the answer: no new top; F nested once more.

## 11. The unlimited system ends [Lean]

`LogicUnity/CrossRepo/RoadFootReachEnds.lean`. Lane B's modules carry the termination of the greater system as a hypothesis, taken from the source. It is now proved, for **all kinds and all forests**:
- `ends`: without any bound every word ends. `ends_bd`: so it does with every bound, also one that depends on the kind.
- `less_reach_all`, `less_reach2_all`: B's comparisons without that hypothesis.

*Proof (Buchholz's, for forests).* W_n: contents all of whose runs end inside a point of kind n; a last leaf of kind j + 1 ≤ n that nothing stops may be replaced by a point j(Z) with any Z from W_j; one of kind > n copies. W_ω: all such leaves may be replaced. Then W_ω ⊆ W_n (feed the copies in one by one), a point j(Z) with Z from W_j keeps W_ω, so every forest is in W_ω, hence in W_0. The step W_ω ⊆ W_n is again the collapse.

It gives no ordinals: the sizes ψ₀(Ω_n) remain from the source or from section 9.

## 12. Checks of the second climb

RoadFootReachEnds: official build here, in no root file; axioms propext, Classical.choice, Quot.sound; no sorry. Programs: all in `scratch/`, they use lane B's `ladder.py` and `onto.py` (`../B/scratch`). `reachtwo.py` had three faulty forms before the present one; the table in `FOR-B.md` is for the last. `wordterm.py` had two, both stopped by undefined terms and not by wrong order; the pure cases (kind 1, and kinds 1, 2, without bound) were right in the first form.

*Not done:* the control m = 1, K = 0 (word 0 3, Γ₀ in Lean) by a direct map. A point of kind 1 has there an index, an argument and what stands before it; one two-place constructor with L below it can hold these only after they are brought into normal form, so a map without values, as in section 9, is not at hand. What agrees is only the size.
