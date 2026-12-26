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

## 5. The dictionary to bounded reach

*Written anew in the third climb. The earlier form had a line "bound m ↔ exponents of height m". It was wrong from m = 2 on.*

**The words.** Each kind i ≥ 1 has a bound m(i): how many points a last leaf of this kind may pass over. For the start 0 N only the list m(1), …, m(N−2) matters. (The leaf N itself has kind N−1 and stands in the first letter; it passes nothing.)

> **Rule** [conjecture as a whole; parts proved, see the table]. Read the list from left to right, with b = 1 at the beginning.
> - bound ≥ 2, finite or not: the next Ω, and b = 1 again;
> - bound 1: b becomes the next power of Ω, that is Ω^(c+1) if b lay in [Ω^c, Ω^(c+1));
> - bound 0: b becomes b + Ω^c.
>
> If K bounds are ≥ 2, the size of 0 N is **ψ₀(Ω_{K+1}^b)**, b written with Ω_{K+1}.

*Closed form.* After the last bound ≥ 2 let there be c bounds 1, and e bounds 0 behind the last of these (all bounds 0 there, if c = 0). Then b = Ω^c·(1 + e). **Everything before the last bound ≥ 2 counts only by the number K; a bound 0 before a later bound 1 does not count.**

| list | start | size | nested system of the same size |
|---|---|---|---|
| (0, …, 0) | 0 N | φ_{N−1}(0) = ψ₀(Ω^(N−1)) | n = 1: F, above it N−2 times L |
| (1) | 0 3 | Γ₀ | n = 1: L, above it F |
| (1, …, 1) | 0 N | ψ₀(Ω^(Ω^(N−2))) | n = 1: one constructor with N−1 arguments, smallest first |
| (0, 1) | 0 4 | Γ₀, as (1) | the same as for (1) |
| (1, 0) | 0 4 | ψ₀(Ω^(Ω·2)) | n = 1: exponent b = Ω·2 |
| (≥2), also (0, ≥2), (1, ≥2) | 0 3; 0 4 | ψ₀(Ω₂), Bachmann–Howard | n = 2: F |
| (≥2, 0) and (1, ≥2, 0) | 0 4; 0 5 | ψ₀(Ω₂²) | n = 2: F, above it L |
| (≥2, 1) and (1, ≥2, 1) | 0 4; 0 5 | ψ₀(Ω₂^Ω₂) | n = 2: L, above it F |
| all ≥ 2 | 0 N | ψ₀(Ω_{N−1}) | n = N−1: F |

**In terms of nested collapses:** n = K + 1; a bound ≥ 2 is one nesting more; a bound 1 gives the top one argument more; a bound 0 puts one level more on top. That lower things are swallowed is on this side the rule of section 4: finite systems below the nested part, and small exponents below greater ones, do not count.

**What is proved, what is tested**

| Statement | Grade |
|---|---|
| **all bounds 0: 0 N has rank φ_{N−1}(0), every N ≥ 2** | [Lean] `RoadFootRankZero.rank_start` |
| **0 N, no bound, or bounds ≥ 2 on the kinds 1, …, N−2: exactly the size of F nested N − 1 times, every N ≥ 2** | [Lean] `RoadFootRankAll.start_eq`, `start_bd`; for plain words `RoadFootRankTable.words_eq` |
| **the same size is that of the terms D_0 τ in Buchholz's notation with D_0, …, D_{N−2}; the supremum over N that of the terms D_0 τ with all D_n** | [Lean] `RoadFootBuchholzLow.start_nu`, `sup_nu`, `start_psi`, `sup_psi` (section 19) |
| **no bounds, any word that begins with 0: its rank is the order type of the normal sums of D_0 a below its term, and each normal term is reached** | [Lean] `RoadFootTermRank.rank_eq`, `word_rank_eq`, `term_word`, `type_psi` (section 23) |
| **K > 0 kinds without a bound or with bounds ≥ 2, then e bounds 0: exactly the terms D_0 τ with τ < Ω_{K+1}^(1+e)** | [Lean] `RoadFootZerosSize.start_eq`, `start_nu` (section 20) |
| the same size as the rank of a word without bounds, 0 (K+2) (2K+4) … (2K+4), e times | [Lean] `RoadFootTermSizes.zeros_eq` (section 24a) |
| **bound 1 on the kind 1, the others arbitrary: 0 3 has rank Γ₀** | [Lean] `RoadFootBoundOne.start_eq` (section 21); the number also in lane B's `RoadFootGamma.rank_top`, for calls written on forests |
| one bound ≥ 2 on the top kind, bounds 0 and 1 below it: the size of F nested twice | [Lean] `RoadFootRankSwallow.swallow_eq`, with lane B's `swallow_all` |
| one bound 1 between kinds without a bound does not count: F nested once less | [Lean] `RoadFootRankTable.between_eq`, with lane B's `between` |
| from below, all lists: K bounds ≥ 2 give at least F nested K + 1 times | [Lean] `RoadFootRankTable.below`, with lane B's `lower` |
| all bounds ≥ 2 are equal, if the others are 0 | [Lean] `RoadFootTwoAll.start_rank'` (lane B) |
| from below: only the kinds with bound ≥ 2 count, whatever the others do, also bounds 1 | [Lean] `RoadFootTwoAll.start_ge` (lane B) |
| only bounds 0 and 1, 14 lists, N ≤ 6 | [computed] `scratch/bounds.py`: up to 81,905 words each, 0 wrong pairs, values in normal form; small terms all hit, except two each for (0,1,0), (0,1,1), (0,0,1) |
| lists u, …, u and then 0 and 1 (u: no bound), 10 lists | [computed] `scratch/bounds2.py`: 0 wrong pairs, values in normal form; not all small terms hit by words of 6 or 7 letters (worst: (u,0), 260 of 9,634 missing) |
| **bounds 0 and 1 below a u do not count, from above** | [computed] `scratch/swallow2.py`, `swallow3.py`: maps words → terms of nested collapses, 27 lists, up to 82,149 words of at most 8 letters, 0 wrong pairs; random words for 9 of the lists, up to 16 letters, but only up to 9 for (u,1,u), (u,1,1,u), (u,1,u,u) |
| the same with a bound 1 above the u as well, lists (1,u,1), (0,u,1), (1,1,u,1), (1,u,1,0), (1,u,0,1), (0,1,u,1), (1,u,1,1) | [computed] `scratch/bounds3.py`: values of counting on, up to 58,354 words, random ones up to 13 letters, 0 wrong pairs, no value above the size |
| *controls:* the maps and values on the words of a list with greater bounds | wrong pairs in each of the 11 tried |

A map or value that respects the order of all reached words gives an upper bound for the rank, since there the order of ranks is that of words (`../B/NOTE-9.md`, section 3). The tests cover short words only. *From below* the mixed lists have only `start_ge`, that is the number K; that the part b above the last u is reached as well was tested only without smaller bounds before it. *Not tested:* lists with 0 or 1 both between and before several bounds ≥ 2, as (1, u, 1, u).

**The smallest mixed case, (1, u), start 0 4: why the bound 1 makes no Ω.** Let kind 1 have the bound 1 and kind 2 none. In a chain of points of kind 2 above the ground:
- At depth ≥ 2 a leaf of kind 1 passes its point and stops at the one below. So from the first point of kind 1 on, all contents of a point count together as *one countable number*: the collapse of what the point below holds up to there.
- In a point of kind 2 on the ground it does reach the ground. But the leaf of kind 2 reaches the ground from every depth, so all of this lies below every further point of kind 2.

So the contents of such a chain are lists whose entries are again lists, or countable numbers, as if kind 1 had the bound 0. For the bound 2 the first point fails: the part Y brought up stands two points below, among what the leaf may still copy (`FOR-B.md`; `RoadFootTwoAll`).

*In one line:* **passing one point makes a number out of a point; passing two makes an Ω.**

**The recipe of the map** (for a proof; lists u…u, 0/1…, u…u, 0…0; s the last of the first block, f the first of the next u). Entry of a child of kind j:
1. kinds ≤ s, and kinds ≥ f in a point of kind ≥ f: list of the contents, collapsed to its own level;
2. 0 < j − s and j < f, on the ground: a marker for j above all entries inside lower kinds, with the list of its contents, not collapsed;
3. such a j in a point of kind k on the ground: (number of bounds 1 among the kinds ≤ min(j, k); v), v the collapse of the row up to and with this child, or of the child's contents alone if no leaf in it can leave it;
4. such a j farther up: v as above, and the rest of the row is left out; if there is no bound 1 among the kinds ≤ j, only the row itself counts;
5. after a child that is stopped by k (kind > k) the collapse of the row is added to v as a second part.
A greater entry removes smaller ones before it, as in a sum. Point 5 was found from wrong pairs such as (0,4,7,11,9,12) < (0,4,7,11,10) and is the least understood.

## 6. Dead ends

- *Bachmann–Howard as the ceiling for n = 2*: false (section 2).
- *A strong system on a lower level as a gain*: swallowed, unless it lies above the nested part, and then it adds only to the exponent.
- *Unary systems nested deeply*: never past ε₀.

## 7. Checks

RoadFoothillSub: official build here, in no root file; axioms propext, Classical.choice, Quot.sound; no sorry. Programs: `scratch/nested.py`, `scratch/nested2.py`. That X ↦ C(D)(X) is a system in the sense of `Sys`, and keeps well-orders, is now [Lean]: `RoadFoothillNest.lean`, `nest`, `nest_wf`; `Col.two` takes a collapse of `nest D` apart into two levels.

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

> **Theorem** [Lean: `RoadFootTwoEnough.top_rank`, lane B; here an independent proof by hand]. For jumps ≤ 2 and the start 0 3, the bound m = 2 gives the same rank as no bound: ψ₀(Ω₂) [the ordinal from the source]. So does every m ≥ 2.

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

*Weak points.* Point 2 is a check of cases which I did once. An earlier form of rule 3 was wrong, and the first tests, 200,000 words, did not show it; the proof did. The code of this section is not in Lean; B's proof does not use it.

***What it changes in section 5.** For jumps ≤ 2 bounded reach goes from Γ₀ (m = 1) to Bachmann–Howard (m = 2) with nothing in between. The systems with nested exponents exist and have sizes in between, but they are not B's words. Lane B has since proved the theorem in Lean by another way (`RoadFootTwoEnough.top_rank`), and for all jumps (`RoadFootTwoAll.start_rank'`).

## 11. The unlimited system ends [Lean]

`LogicUnity/CrossRepo/RoadFootReachEnds.lean`. Lane B's modules carry the termination of the greater system as a hypothesis, taken from the source. It is now proved, for **all kinds and all forests**:
- `ends`: without any bound every word ends. `ends_bd`: so it does with every bound, also one that depends on the kind.
- `less_reach_all`, `less_reach2_all`: B's comparisons without that hypothesis.

*Proof (Buchholz's, for forests).* W_n: contents all of whose runs end inside a point of kind n; a last leaf of kind j + 1 ≤ n that nothing stops may be replaced by a point j(Z) with any Z from W_j; one of kind > n copies. W_ω: all such leaves may be replaced. Then W_ω ⊆ W_n (feed the copies in one by one), a point j(Z) with Z from W_j keeps W_ω, so every forest is in W_ω, hence in W_0. The step W_ω ⊆ W_n is again the collapse.

It gives no ordinals: the sizes ψ₀(Ω_n) remain from the source or from section 9.

## 12. Checks of the second climb

RoadFootReachEnds: official build here, in no root file; axioms propext, Classical.choice, Quot.sound; no sorry. Programs: all in `scratch/`, they use lane B's `ladder.py` and `onto.py` (`../B/scratch`). `reachtwo.py` had three faulty forms before the present one; the table in `FOR-B.md` is for the last. `wordterm.py` had two, both stopped by undefined terms and not by wrong order; the pure cases (kind 1, and kinds 1, 2, without bound) were right in the first form.

*Not done:* the control m = 1, K = 0 (word 0 3, Γ₀ in Lean) by a direct map. A point of kind 1 has there an index, an argument and what stands before it; one two-place constructor with L below it can hold these only after they are brought into normal form, so a map without values, as in section 9, is not at hand. What agrees is only the size.

# Third climb: mixed bounds

The result is section 5. Everything there under [computed] is from this climb.

## 13. How the rule was found, and dead ends

- For bounds 0 and 1 I wrote down lane B's values with a bound for each kind. The first two forms had wrong pairs. What was missing: points of kind 0 behind a leaf that copies from below count with that leaf; and a leaf that is stopped can be lowered to one that is not.
- (1, 0) has b = Ω·2 and not Ω + 1, as I first expected: a stopped leaf of kind 2 is lowered to kind 1, which passes.
- With bounds 1 below a u, values as in `bounds2.py` leave normal form; the order was right, but this shows nothing. Terms of nested collapses, where every term is allowed, and values counted on after all parts, do not have this gap.
- Plain tags for the kinds on the ground fail (first at (0,2,4,6,8,10) < (0,3)): the marker of a kind must lie above everything a lower kind can hold.

*Beyond these systems.* The reason for "two are enough" needs that a copy, once brought up, stands where the next leaf can copy it again. A rule that looks back only one step, or that may not copy what was itself copied, would not have it.

## 14. Checks of the third climb

Programs only, no Lean. `swallow2.py`, `swallow3.py` and `bounds3.py` had faulty forms before the present ones, each found by wrong pairs and then changed; so the maps are fitted to short words, and the longer and random words are the real test. All numbers are for the last forms. `swallow.py` is kept as a failed attempt, `swallow1.py` is the map for (1, u) alone.

*Runs that did not finish:* random words of up to 14, 15 and 16 letters for the three lists that begin with u and have a bound 1. The terms grow very large (one run held about 17 GB when it was killed); such runs need `ulimit -v`. Repeated with at most 9 letters, about 2,000 words each: 0 wrong pairs.

# Fourth climb: the ordinals in Lean

## 15. What is proved [Lean]

Words 0 N as in section 5; one row, changed at the end. `start n` in Lean is the word 0 (n+2).

| Module | Content |
|---|---|
| `RoadFootRankZero` | bound 0 everywhere: `rank_start`, the rank of 0 N is `veblen (N−1) 0`: ε₀ for 0 2, φ₂(0) for 0 3 |
| `RoadFoothillNest` | the nested collapse as a `Sys`; two levels as one structure, `Nested` |
| `RoadFootRankNest` | no bound, `start_le`: the rank of 0 3 is at most the size of F nested twice over two points |
| `RoadFootRankLow` | the other half and `start_eq`: **equal**. `start_bd`: the same for every bound ≥ 2 on kind 1. `exists_size`: such a collapse exists |

The size does not depend on the collapse chosen (`Col.type_unique`).

**At most.** The map of section 9 needs its lists in descending order. A sum without loss, x ⊕ y = c(y, c(x, y)) with the smaller argument first, does without: no normal forms.

**At least.** No map from terms to words, but ranks:
1. Let Λ be an ε-number above all sizes in question. A term of level 1 gets an ordinal, c(x, z) ↦ ω^ω^(Λ+1+x)·(z+1). This is increasing.
2. X *realizes* α if the calls inside X, with a free leaf of kind 1 replaced by a point of kind 0 with any large contents, go up to α. Contents built from points of kind 1 realize all ordinals made with +, ω^(Λ+·) and small parts.
3. *Collapse* (`main`): if X realizes more than the value of q, and the rank of P 1(X) is above all points in q, then it is above ϑ₀(q). Induction on the rank of P 1(X). A free leaf at the end of X brings up the word itself, as often as wanted; at some step these contents are above all points in q, and they are the "large contents" of 2.
4. The word 0 3 is above every word with jumps ≤ 2 (`below_start`).

Step 3 is the counterpart of step 3 in section 9: the condition on the parameters of ϑ₀ is used up by the copies of the word in itself.

## 16. Checks of the fourth climb

All four modules: official build here, in no root file; no sorry. Axioms of `rank_start`, `start_eq`, `exists_size` (printed on the T14): propext, Classical.choice, Quot.sound. No programs were needed. Dead end: a direct map from terms to words in Lean; it needs normal forms, the realizers do not.

# Fifth climb: all N

## 17. 0 N without bounds is F nested N − 1 times [Lean]

`Fn 0` is F, `Fn (n+1)` the collapse of `Fn n` read as a system (`RoadFoothillIter`). A collapse of `Fn n` has n + 1 levels. `start_eq n`: the rank of 0 (n+2) is the order type of the collapse of `Fn n` over two points.

| Module | Content |
|---|---|
| `RoadFoothillIter` | `Fn`; `Lev`, `ex_lev`: a collapse of `Fn (n+1)` taken apart into its bottom level and a collapse of `Fn n` |
| `RoadFootRankUp` | at most, all n: `start_le` |
| `RoadFootRankGame` | contents of a point of kind k as a game; `coll`, the collapse from level k + 1 to level k, for any system above |
| `RoadFootRankAll` | at least; `start_eq`, `start_bd`, `exists_size` |
| `RoadFootRankSwallow`, `RoadFootRankTable` | the lists of bounds, with the theorems of lane B |

**At most.** The map of section 9: a point of kind k enters with the code of its contents, collapsed down to level k. All levels are seen from the top one (`Fl`), so there is one order and one induction.

**At least.** What changed against section 15:
1. *A game for each level.* Contents of a point of kind k. A free leaf of kind ≤ k is replaced by a point with contents given from outside, one V i for each kind i < k; a leaf of greater kind stops at the bottom. That this ends is `RoadFootReachEnds.all`.
2. *What may be asked.* "X realizes e" asks only for elements e′ < e, and for each e′ only with V i above all points of level i in e′. What is allowed for a point x is itself said by the realizers one level lower. So one predicate on the level below carries all lower levels, and the proof is a recursion on the number of levels above, over any well-order of points.
3. *The collapse without ordinals.* `coll` goes by induction on the game, not on ranks: if X realizes more than q, and P (k+1)(X) all points in q, then P (k+1)(X) realizes ϑ(q). By the last leaf of X: it stops inside; it goes to a kind below k (then the same V serves both levels); it has kind k + 1 (then the contents given from outside are the word's own earlier copies); it has kind 0.
4. *One Λ is enough*, not one for each level. Only the top level needs sums. There the points of the level below are ε-numbers. So each part of a sum can be read off, and no small ordinal hides a part.

**What the step from N to N + 1 needs:** nothing but the recursion of 2. In the half "at least" only the top level knows F. For another system on top, that level has to be done again (`rec`, case 0): values of its terms as sums, and what a point adds.

## 18. Checks of the fifth climb

All six modules: official build here, in no root file. No sorry. Axioms of `start_eq`, `start_bd`, `exists_size`, `words_eq`, `below`, `between_eq` (printed on the T14): propext, Classical.choice, Quot.sound. No programs. `RoadFootRankNest` and `RoadFootRankLow` are now the case n = 1; `RoadFootRankLow` still serves for ranks and small lemmas.

# Sixth climb: Buchholz's terms, zeros above, bound 1

Ω_{K+1} is the term D_{K+1} 0. "Buchholz's notation" is here the ν-collapse of X ↦ ω^X after Freund and Rathjen, as formalised in `RnDilatorIteratedCollapse`: terms D_k τ, τ a falling list of terms (a sum), present just if G_k τ < τ. What is proved speaks of the order types of such terms. That they are the ordinals ψ₀(…) of the set-theoretic definition is the literature, not Lean.

## 19. 0 N without bounds in Buchholz's notation [Lean]

| Module | Content |
|---|---|
| `RoadFootLevels` | `Lv m T`: what the upper half needs from a tower of m + 1 levels, without systems; `start_le_of` |
| `RoadFootBuchholz` | `Bz m X`: orders like Buchholz's terms with all levels ≤ m; their sums form such a tower |
| `RoadFootBuchholzLow` | terms with levels ≤ m go into every tower (`ex_low`); `start_nu`, `sup_nu` |

So the step to the literature that was left in section 17 is gone. Both halves are maps between towers; no ordinals are computed.

## 20. Bounds 0 above the last bound ≥ 2 [Lean]

`start_eq`: the kinds 1, …, K have no bound or bounds ≥ 2, K > 0, the kinds above have the bound 0. Then 0 (K+e+2) has the size of the D_0 τ with τ < Ω^(1+e), Ω = D_{K+1} 0. (K = 0: φ_{e+1}(0), section 15.)

- *At most* (`RoadFootZerosUp`; any bounds on 1, …, K). A point of kind K + i, i > 0, behind S enters with D_K(M + Ω^i·ω^v), v the value of its contents, M the greatest argument of level ≥ K in S and in the contents.
- *At least.* `RoadFootZerosGame`: the game of section 17 with one move more, and `coll` in Buchholz's terms: from D_{k+1}τ to D_k τ. This is shorter to state than with systems, since D_k τ < D_k τ′ is τ < τ′. `RoadFootZerosTop`: on level K, behind a word that realizes p + D_K τ,
  - kind K with contents that realize D_K τ + ρ, ρ < Ω, adds D_K(τ + ρ);
  - kind K + i with contents y makes it p + D_K(τ + Ω^i·ω^y).

  `RoadFootZerosDown`: the last leaf of kind K + i + 1 goes through all of this (`reach`, induction on the term asked for), so every sum has a realizer (`sums`). `RoadFootZerosSize`: down to level 0.
- *The place of D_K τ* (`dl`) is defined for every τ, also if D_K τ is no term. Without this the steps would need normal forms all the time.

## 21. Bound 1 on the kind 1: Γ₀ [Lean]

`RoadFootBoundOne.start_eq`: rank of 0 3 = Γ₀ for the step relation itself, whatever the other bounds are. **The number is not new here:** lane B has it in `RoadFootGamma.rank_top`, for a call function on forests whose agreement with the words was checked by program. I saw that module only after my proof. New is the statement for `Step (Bd m)`, and a proof that uses levels only:
- *At most* (`RoadFootBoundOneUp`): contents of a point of kind 1 have the value Ω·a + b; the point goes ω^b places further in φ_{1+a}. A point of kind 1 inside adds to a ω to the power of its value on the ground *with all that stands before it*.
- *At least:* `lv0`: a point of kind 0 in the contents adds to b. `lv1`: a last leaf of kind 1 raises the index by 1. `pass`: a last leaf of kind 1 one point deeper passes that point; level a becomes level φ_{a+1}(0). Repeating it gives Γ₀.

*For lists with a bound 1 above K kinds without a bound:* `lv0`, `lv1` and `pass` are the pattern for the top level in the place of `RoadFootZerosTop`; `RoadFootZerosGame.coll` and `step` need no change below level K, but the game needs the passing move. Not begun.

## 22. Checks of the sixth climb

All ten modules: official build here, in no root file. No sorry. Axioms of `start_nu`, `sup_nu`, `sup_psi`, both `start_eq` and `RoadFootZerosSize.start_nu` (printed on the T14): propext, Classical.choice, Quot.sound. No programs. A slip: a draft of mine had the name of lane B's `RoadFootGamma` and for some minutes replaced the copy *on the T14*; put back and built again (same checksum). The file in the repository was never touched.

# Seventh climb: every word is a term

Words that begin with 0, no bounds. `scratch/word_terms.py`, and in Lean `RoadFootTermMap`, `RoadFootTermSelf`, `RoadFootTermRank`.

## 23. The statement [Lean]

Terms are written out: rows of children D_k a, falling, k finite; D_k a is normal if a is normal and all of G_k a is below a, with Buchholz's G_k (contents of all points of kind ≥ k reached through such points). A term is a word in the plainest way: **D_k a is a point with jump k + 1 and contents a.** So D_0(D_1 0 + D_0 0) is 0 2 1.

> 1. Each word w has a term; the terms are exactly the normal sums of terms D_0 a, and rank w ≤ rank w′ exactly if term w ≤ term w′ (`rank_le_iff`, `term_ot`).
> 2. A normal term, read as a word, has itself as its term (`term_word`). So each word has the rank of exactly one word that is written like a normal term (`rank_term`).
> 3. **The rank of w is the order type of the normal terms below the term of w** (`rank_eq`, for lists of numbers `word_rank_eq`).
> 4. All words together have the order type of all these terms, and this is the order type of the D_0 τ in the notation of Freund and Rathjen with all D_n (`sup_eq`, `type_psi`). [literature] That is the ordinal of Π¹₁-CA₀.

*Words without bounds, up to equal rank, are Buchholz's notation with D_0, D_1, D_2, …; normal terms are the words in normal form.* 0 N is D_0 D_{N−1} 0 (`start_term`).

*Not covered:* words with bounds; ω as an index. Point 4 speaks of order types only.

## 24. From lane C's values to terms

Lane C's value on level j (`RoadFootRowAll.v j`) is not yet Buchholz's term: contents of a D_j have children of kind ≤ j + 1 only, and the condition looks only at points of kind j. The map `ph j`: let the row begin with D_{j+1} z, and let M be the children of z of kind ≥ j + 2. If M is not empty, put M in front, and leave out D_{j+1} z if z = M. (All children first mapped on their own level.) Example: 0 3 has the value 0 2 5, that is D_0 D_1 D_2 0, which is not normal for Buchholz; its term is D_0 D_2 0.

- *Order* (`ph_lt`): M grows with z; equal M are followed by the old comparison.
- *Normal* (`ph_b`): for G_j a < a it is enough to look at points of kind k ≥ j that are reached through kinds > k (`gb_of`). For k = j this is lane C's condition, `gp_ph`. For k > j it follows since z is at most the new row.
- *All terms* (`ph_onto`): backwards, D_{j+1} M goes in front again, unless the rest begins with a D_{j+1} z, z ≠ M, whose great part is M. For a normal term this is a normal value: between M and M + rest there are only rows that begin with M (`between`), and such a row cannot be a part of M.
- *The word of a term* (`self`): by the last child. A child of kind ≤ j + 1 is added on both sides (`fx_snoc`); a greater child closes the whole row one level higher (`fx_close`), and this is the case z = M.

**For another agent:** *to show that a value belongs to a term, read the term itself as a word. Induction on the last letter then replaces the search for a word that reaches the term.*

## 24a. Bounds 0 above, as a word without bounds [Lean]

`RoadFootTermSizes.lit`: the written terms with levels up to m satisfy the axioms `RoadFootBuchholz.Bz m`, so the sizes of sections 19 and 20 are statements about written terms. `zeros_eq`: bounds ≥ 2 or none on the kinds 1, …, K, K > 0, the bound 0 above: **0 (K+e+2) has the rank of the word 0 (K+2) (2K+4) … (2K+4), e times 2K+4, without any bound.** With K = 1: (none, 0), start 0 4, has the rank of 0 3 6 without bounds; (none, 0, 0), start 0 5, that of 0 3 6 6.

The other sizes of section 5, written as words without bounds [hand, only from the ordinals]: all bounds 0, φ_{N−1}(0): 0 2 4 … 4 with N − 2 times 4. Bound 1, Γ₀: 0 2 4 6. All bounds 1, 0 N: 0 2 4 6 … 6 with N − 2 times 6. Bounds ≥ 2 on K kinds and then 1: 0 (K+2) (2K+4) (3K+6). *A bound 0 at the end is one more point beside the others, a bound 1 one point deeper.*

## 25. Checks of the seventh climb

Program: rows for D_0 a with at most 7 points. Values: 5,362 normal ones, `ph` increasing, images normal, inverse correct. Terms with kinds ≤ 3: 45,177, all come back through the inverse and through the word itself, 0 failures. First form of the inverse was wrong (377 failures: the case z = M). Runs with kinds ≤ 5, or with 8 points, ended for lack of memory (5 GB) before the last tests.

Lean: official build here, in no root file, no sorry. Axioms of `rank_eq`, `word_rank_eq`, `term_word`, `start_term`, `sup_eq`, `type_psi`, `ph_onto`, `zeros_eq`, `lit` (printed on the T14): propext, Classical.choice, Quot.sound.

## 26. Last bound 1: left unfinished, now with lane B

For the bounds (none, …, none, 1), T the last kind. Claim, not proved: 0 (T+2) has the rank of the word 0 (T+1) (2T+2) (3T+3) without bounds.

- *A rule* [computation], `scratch/last_one.py`: below T as without bounds. As contents of a T-point, children are added one after the other, and a child of kind T counts as (T, g), g = the row up to it, closed one level lower. `scratch/last_one_steps.py` with lane C's `testlim` (8 copies): no step fails to lower the value, no smaller value left out, for (1) with length 7 (9,524 words), (none, 1) with length 7 (62,040), (none, none, 1) with length 6 (26,607). `scratch/last_one_normal.py`: contents of the 0 with at most 7, 6, 5 points (T = 1, 2, 3; 64,978, 107,724, 46,948 rows): all values normal in lane C's sense, never more than two T-points right above each other.
- *Lean draft* [sandbox: compiles on the T14, no sorry; not in the library], `scratch/RoadFootLastOneUp.lean`: the values `v`, `s`, `g`, `q`, and that they fall for the parts of a step: `lo_zero`, `lo_copy` (leaf of kind 0), `lo_base`, `lo_chain`, `go_i`, `go_l`, `go_s` (leaf of kind ≤ T), `go_K0`, `go_K1` (a T-leaf that passes no or one point). Missing: these put together for a step of `Bd m`; that all values are normal; that they stay below the claimed term.
- *Plan for "not less"* [hand, not checked]: in words with at most two T-points right above each other, a step without bounds is also a step with the bound 1, and gives such a word again. So their rank with the bound is at least that without. The words below 0 (T+1) (2T+2) (3T+3) after one step are of this kind; they embed in what 0 (T+2) reaches (`RoadFootReachOne.lift_rank`).

---

*Eighth climb, 26 December 2026: other copying rules on one row.*

## 27. When does a rule have the size of a collapse? One nesting [Lean, `RoadFootDiag`]

*Setting.* A row of points; the last one, with contents w, is changed according to the type of w:

| type of w | the last point becomes |
|---|---|
| zero | nothing |
| succ w′ | any number of points w′ |
| lim f | one point f n |
| dia D (the last leaf looks for the point itself) | D(∅), D(D(∅)), D(D(D(∅))), …; D(y) is w with the row y in the place of the leaf |

Contents have values in any well-ordered set Q. Each q ∈ Q has finitely many *parts*, which are values of rows. q is *normal* if its parts lie below its own collapse. (Buchholz's G q < q.) No system need be finite, and no order between constructors is prescribed.

> **(i) Values fall:** w′, f n and D(y) lie below w. For dia: D(y) grows with y, and its parts are at most y or parts of D(∅).
> **(ii) Nothing normal is left out:** if p < w is normal, then p ≤ w′, or p < f n for some n, or, for dia, p ≤ D(y) as soon as all parts of p are below y.
>
> **Then a row of normal contents w₁, …, w_k has the rank ω^c(w₁) + … + ω^c(w_k), where c(w) is the order type of the normal elements below w** (`rank_eq`, `rank_point`).

So (i) and (ii) speak of one content at a time; nothing about runs has to be shown. The core is `cof`: the iteration D(∅), D(D(∅)), … passes every normal element below w, by induction on that element. The collapse c exists for every well-ordered Q and every choice of finite sets of parts (`ex_coll`), and is countable if countably many parts give only countably many elements (`c_lt`). `normal_of`: q′ < q is normal if its parts are bounded by parts of every normal element between; with this no digits have to be compared.

**n nestings** [hand, a sketch; Lean only for n = 1]. Points have kinds 0, …, K, and on top there are further points with rows of kinds ≤ K inside. A leaf of kind j looks for the first point of kind < j. *If (i) and (ii) hold for every row that ends with a top point, for all j ≤ K + 1, with "parts of level ≥ j − 1" (Buchholz's G_{j−1}) in place of "parts", then they hold for all rows, and the rank is counted by the terms D_0 a over the top, with K + 1 collapses.* Reason: a point of kind k with contents w takes over the type of w; only dia_{k+1} finds its point there and becomes lim, and that is `cof` on level k; dia_j with j ≤ k passes on. So only the top has to be checked.

## 28. The example: points that keep several rows

*The rule.* Kinds 0, …, K as in lane B's system without bounds. Above them top points of the types 0, …, s − 1; type t keeps m_t ≥ 1 rows of points of kinds ≤ K. Write T = K + 1.
- A top point with all rows empty is a leaf: type 0 is the leaf of kind T, as before. Type t + 1 becomes type t, and its first row receives what a leaf of kind T would fetch.
- A leaf 0 at the end of row i, not the last one, goes away, and row i + 1 receives what a leaf of kind T would fetch.
- A leaf 0 at the end of the last row: the top point is copied.
- Leaves of other kinds act as always; for them a top point is a point of high kind.

*In one line:* **a leaf 0 in an earlier row is a leaf T in the next one.**

*Size.* The order is: kind and type first, then row by row. So the top is ω^(Ω + Ω^(m_0) + … + Ω^(m_(s−1))) with Ω = Ω_{K+1}, and

> **the size is ψ₀(Ω_{K+1}^b), b = 1 + Ω^(m_0 − 1) + … + Ω^(m_(s−1) − 1).**

By section 2 this is the size of D nested K + 1 times, for a finite system D with exponent b. All sums of powers of Ω with finite exponents occur. **So for every finite D with exponent b ≥ 1 there is such a rule on one row** [hand, from sections 2, 3 and 27]. L alone has no b; nested n + 1 times it is the supremum of all finite systems nested n times, so here it needs a leaf that chooses s and the m_t.

*This answers outpost 14* [hand]: b = Ω + 1 comes from points with two rows and, above them, points with one row. No list of bounds gives it.

| rows | K = 0 | K = 1 |
|---|---|---|
| none | ε₀ | ψ₀(Ω₂) |
| 1 | ψ₀(Ω²) = φ₂(0) | ψ₀(Ω₂²) |
| 2 | Γ₀ | ψ₀(Ω₂^Ω₂) |
| 2, and above it 1 | ψ₀(Ω^(Ω+1)) | ψ₀(Ω₂^(Ω₂+1)) |
| 3 | ψ₀(Ω^(Ω²)) | ψ₀(Ω₂^(Ω₂²)) |

The third and fifth lines are the claimed sizes of the lists with bounds 1 at the end. *One bound 1 more and one row more do the same.*

**In Lean for K = 0** (`RoadFootRowsTuple`), any s and any m_t ≥ 1, in the form without the leaf T: a type-0 point with empty rows simply falls away. Then b has no "1 +" in front, and the first line above belongs to one row. `cond`: (i) and (ii) hold. `rank_word`: the rank of a point 0 is ω to the order type of the normal elements below its contents. `onto`: every normal element is reached. **`rank_start`: a point 0 with only a leaf of type t in it has the size of the whole collapse over the types below t.** Not in Lean: the names of these sizes, and that this collapse has the size of `Col` for the finite system D.

*Program* (`scratch/rows.py`), the form with the leaf T; for each normal term D_0 a with few points: calls with n < 9 or 10; do they go down, stay normal, and pass the next smaller term of the list?

| K | rows | terms | failures |
|---|---|---|---|
| 0 | 1; 2; 3 | 1,783; 5,270; 2,781 | 0 |
| 0 | 2,1; 1,2; 1,1,1 | 3,481; 3,902; 5,709 | 0 |
| 1 | 1; 2; 3; 2,1 | 6,240; 15,136; 4,583; 4,812 | 0 |
| 2 | 2 | 9,518 | 0 |
| *control: the next row receives leaves only* | K = 0: 2; 2,1; K = 1: 2 | 1,353; 823; 2,527 | 23, 19 and 86 terms left out |

At most 8 points, less for some lists.

**For another agent:** *to find the size of a new rule on one row, write for each kind of last leaf which of the four types it gives, and check (i) and (ii). To invent a rule for a given D, read the fundamental sequences of its terms: cofinality 1, ω, or Ω_j is succ, lim, dia_j.*

## 29. Beyond all finite nestings: a leaf with the label ω [Lean, `RoadFootLabel`]

*What is needed.* With finite labels and calls that never make a label greater than those present, no word goes beyond: each stays below some 0 N, and the supremum is the order type of all D_0 a with finite indices (sections 17 and 23) [Lean, for free choice of the stopping place]. So one sign is needed whose calls give labels without a bound.

*It is enough.* Take labels from a well-order, and lane N's rule (`FoothillLabels.St`, all runs end by `hydra_wf`): **a leaf takes any smaller label**, and passes only points with greater labels than the new one. No limit case, no fundamental sequence.

> - Finite labels: the same ranks as words without bounds (`rk_eq`).
> - **A point 0 with a leaf ω in it has as rank the order type of all normal sums of D_0 a with all D_n** (`rk_omega`, `rk_omega_psi`), the supremum of 0 2, 0 3, 0 4, …
> - One more point ω, 0(ω(ω)), is beyond it (`rk_beyond`), and so is 0(κ) for every label κ > ω (`rk_next`).

[literature] The first is ψ₀(Ω_ω). By section 4 [hand] this is the supremum of all finite D nested finitely often. So the answer to the question is yes: **one row, with labels up to ω, goes beyond all of them, and no second row is needed.** What the word carries is one new sign, ω as a jump. Written with numbers, a letter is the sum of the jumps on its path: 0 ω. The jump is found again from the two letters, since a + δ = b has only one solution δ; that the parent is found again too, for every word, is not checked.

*Expected, not proved:* 0(κ) has the size of the terms D_0 a with indices below κ, ψ₀(Ω_κ) for κ ≥ 1, for each label κ. Upper half: values as in section 23 with ordinals as kinds. *Question:* section 23 uses "children of kind ≤ j + 1" and closes a greater child level by level. **What takes the place of this closing at a limit label, where there is no level next below?** Buchholz's terms allow D_ω directly in D_0, so one may start from them and not from lane C's values.

## 30. Checks of the eighth climb

Lean: official build here of `RoadFootRowsTuple` (with `RoadFootDiag`) and `RoadFootLabel`, in no root file, no sorry. Axioms of the theorems named in sections 27 to 29 (printed on the T14): propext, Classical.choice, Quot.sound. Two conditions were changed while proving: for lim one needs p < f n, not p ≤ f n (otherwise only one copy of the last point below is reached); and the parts of an element may also be 0. The sizes in the table of section 28 rest on sections 2 and 3, which are by hand.

## 31. Every label: 0(κ) has exactly the size of the terms D_0 a with indices below κ [Lean]

This proves the statement expected at the end of section 29, both halves, for labels from **any** well-order with a least element ⊥, successors and limits alike. A *normal sum* is a falling sum of Buchholz's terms D_0 a in normal form, indices from the well-order.

> - **`rank_eq`: read a normal sum as a hydra (lane N's `FoothillLabels.St`). Its rank is the order type of the normal sums below it.**
> - **`rank_leaf`: for every label κ > ⊥, the point ⊥ with only the leaf κ in it has as rank the order type of all normal sums with all indices below κ.**
> - **`height`: the hydra with all labels below κ has this same height**, taken over all its forests, normal or not, with any labels at the ground. `height_all`: so it is for all labels of a well-order without a greatest one.
> - `sums_wf`: the normal sums over any well-order are well-ordered.
> - `type_omega`: for κ = ω the order type is the one of section 29, which was reached there through lane C's values.

[literature, hand] The order types are ψ₀(Ω_κ), for κ ≥ 1 as an ordinal, **as long as κ is not greater than the first fixed point λ of section 33**; beyond λ the usual ψ₀(Ω_κ) stands still up to Ω₁, and the order types here go on growing. The names are not in Lean.

**The answer to the question of section 29: nothing is needed in place of the closing at a limit.** No collapsing function, no values and no fundamental sequences are used. There are three facts about terms as written:

1. *Calls fall* (`call_lt`). Clear from the order: index first, then contents.
2. *Calls with greatest reach keep normal sums normal* (`call_nrm`). Let U be the contents of a point of index k before the call and U' after it. One shows for every c with U' ≤ c ≤ U: each h in G_k(U') is below c, or at most some element of G_k(c). Suppose now that some g in G_k(U') has g ≥ U', and take the smallest one in size. Put c = g and h = g: then G_k(g) has an element ≥ g, which is in G_k(U') too and smaller in size. Contradiction.
3. *Each smaller normal sum s is passed by one call* (`pass`). Follow s along the path to the last leaf. Where they part, s has a point of some index i < κ. **The call takes just this i.** That s is normal bounds the contents of this point, and by induction on their size a finite number of copies is enough. At a limit κ nothing changes: the term itself says which i to take.

From 1 to 3 and `hydra_wf` one gets the well-order of the normal sums and the ranks at once.

*Free reach.* `St` lets a leaf copy a shorter part of the path. Such calls can leave the normal sums, e.g. 0(2(1(0(2)) 1)) → 0(2(1(0(2)) 0(1(0(2))))). They do not raise the rank: `RoadFootIndexReach.sim`, the argument of `RoadFootReachMono` for any labels.

*For finite labels* this is a second and shorter way to the ranks of the normal words without bounds (sections 23 to 25), without collapses. It does not give the term of a word that is not normal.

*Program* (`scratch/labels.py`), labels 0, 1, 2, ω, ω + 1 in the terms, results also with 3: all normal terms D_0 a up to a size, calls with greatest reach, up to 6 or 7 copies.

| points | terms | not falling | not normal | next smaller term not passed |
|---|---|---|---|---|
| ≤ 5 | 1,991 | 0 | 0 | 0 |
| ≤ 6 | 16,839 | 0 | 0 | 0 |

With shorter reach (terms with ≤ 6 points, one copy): 12,878 results, 1,168 of them not normal.

*Not shown:* the rank of a single hydra that is not normal, as a term (for finite labels: section 24); κ = ⊥ (the leaf ⊥ in a point ⊥ has rank ω).

**For another agent:** *to find the ranks of a rewriting system on terms with a normal form, no ordinals are needed: show that calls fall, that they keep the normal form, and that every smaller normal term is passed by one call. For the second, take the smallest counterexample in size and compare it with itself.*

## 32. Checks of the ninth climb

Lean: official build here of `RoadFootIndexHeight` (with `RoadFootIndex`, `RoadFootIndexReach`, `RoadFootIndexRank`), in no root file, no sorry. Axioms of the theorems named in section 31 (printed on the T14): propext, Classical.choice, Quot.sound.

## 33. The size as a function of the label [Lean, `RoadFootIndexSize`; the names by hand]

f(κ) is the order type of the normal sums with indices below κ, so the size of the hydra with labels below κ (section 31). The labels are a given well-order.

> - `size_map`: f(κ) depends only on the order of the labels below κ.
> - `size_lt`, `le_size`: f is strictly increasing, and κ ≤ f(κ). (Here f(0) = 1, the empty sum.)
> - `size_lim`: at a limit κ, f(κ) is the supremum of the f(μ), μ < κ. *A term has only finitely many indices.*
> - `size_countable`: countably many labels below κ give a countable f(κ).
> - **`fix_ct`: above each countable label κ₀ there is a first countable κ ≥ κ₀ with f(κ) = κ. It is the supremum of κ₀, f(κ₀), f(f(κ₀)), …** (`ex_fix`: the same for any well-order in which these values and suprema exist.)

So for this κ the hydra with labels below κ has as size the order type of its own labels.

**Which ordinal is the first fixed point λ?** Take a collapse with ξ ↦ Ω_ξ among its closure functions, so that Ω_ξ is a value for each ξ already reached.

> λ = **ψ₀(Ω_Ω)**, Ω = Ω₁ [hand, no second reader].

- *λ is at most this.* ω is in the closure set of Ω_Ω. With a countable ξ also Ω_ξ is in it, and Ω_ξ < Ω_Ω, so ψ₀(Ω_ξ) is in it too. So all members of ω, f(ω), f(f(ω)), … are in it, and its countable members are an initial segment.
- *It is at most λ.* Let ψ₀(ξ) be formed with ξ < Ω_Ω. The greatest cardinal ≤ ξ is Ω_ρ for a countable ρ formed before (a greater ρ gives at least Ω_Ω). By induction ρ < λ, so ψ₀(ξ) ≤ ψ₀(Ω_{ρ+1}) < λ. Sums, and the φ-function if it is a closure function, do not lead out of λ.
- *f(κ) = ψ₀(Ω_κ) needs that the indices below κ are all reached*, that is κ ≤ ψ₀(Ω_κ). This is so up to λ. From λ on ψ₀(Ω_κ) = λ for all κ ≤ Ω₁, but f(λ + 1) > λ.

*Sources.* [literature, read] M. Rathjen, *Investigations of subsystems of second order arithmetic and set theory in strength between Π¹₁-CA and Δ¹₂-CA + BI: part I* (2010), sections 9, 10, 16: there Φ0ξ runs through the uncountable cardinals and is a closure function, so this ordinal is written ψ0(Φ0Ω₁). It does not occur by itself in the final list; ψ0(ε_{(Φ0Ω₁)+1}) is there as an upper bound for ID_{≺*}, ID* + (BI) and KPl*. The ordinal ψ0(Φ10) of Π¹₁-TR₀ is greater: it also uses uncountable indices. [memory] |ID_ν| = ψ₀(ε_{Ω_ν+1}); since this lies between ψ₀(Ω_ν) and ψ₀(Ω_{ν+1}), going from ν to |ID_ν| again and again has the same limit λ. No source was found that states this for λ in these words.

## 34. The normal term of any hydra, any labels [computed; proved in section 36]

The rank of a hydra X that is not normal, with any labels at the ground too, is the place of a normal sum `term X`. Rows are read from the left. *V ⊕ e*: leave out the children of V that are smaller than e, then put e behind. v_j(X) is the normal contents that a point of label j has instead of X.

> **Rule.** v_j(nil) = nil. Let X = S k(Z), V = v_j(S), e = k(v_k(Z)).
> 1. If k < j: v_j(X) = V ⊕ e.
> 2. If k ≥ j: let m = v_j(Z). The *result with e* is V ⊕ e if this is greater than m; otherwise m if all children of m are ≥ e; otherwise m ⊕ e.
> 3. If k > j + 1, go down through the labels q = l + 1 < k, greatest first, where l is a label ≥ j in X. *(Corrected: j itself counts only if it occurs in X. Otherwise the recursion would not end below a limit label.)* If v_q(X) is the present result, stop. Otherwise take e = q(v_q(X)) and form the result with this e.
>
> At the ground: `term` (S k(Z)) is the result with V = `term` S, m = `term` Z and e = 0(v_0(Z)) for k = 0, e = 0(v_0(X)) for k > 0.

*In words.* Step 2: a point k(Z) may be worth less than what is in it, and then the contents count; so 0(1(2)) has the term 0(2). Step 3: S may hold something that counts in a point j but is out of sight for the points of label ≥ q; so 0(0(2) 2) has the term 0(2 1(2)), not 0(2 2).

*Limits.* Only finitely many labels q come into question, and **a leaf of limit label goes down in the same way**: 0(0(ω) ω) has the term 0(ω 1(ω)), not 0(ω ω). A first rule that went down one label at a time and stopped at limits was wrong just here.

*What is tested.* (a) `term X` is a normal sum; (b) `term t` = t for normal sums; (c) each call makes the term smaller; (d) the next smaller normal sum of a list is reached or passed by one call. If (a), (c) and (d) hold for all hydras and all smaller normal sums, then by induction on `hydra_wf` the rank of X is the place of `term X`, that is the order type of the normal sums below it [hand, as `R_le` and `le_R` in `RoadFootIndexRank`].

| hydras X | labels | number | list for (d) | (a) | (b) | (c) | (d) |
|---|---|---|---|---|---|---|---|
| ≤ 4 points | 0,1,2,3; 0,2,ω,ω+1; 0,1,3,ω | 3,940 each | 3,901 | 0 | 0 | 0 | 0 |
| ≤ 5 points | 0,1,ω; 0,2,3; 1,ω,ω+1; 0,ω,ω+2; 0,1,2 | 11,496 each | 39,230 | 0 | 0 | 0 | 0 |
| *control: without step 3* | 0,1,2,3; 0,2,ω,ω+1 | 3,940 each | 3,901 | 0 | 0 | 3; 3 | 95; 107 |

Numbers of failures; `scratch/anylabels.py`, calls with greatest reach, below 7 copies (8 in the second line). With below 5 copies (d) fails in the second line, because terms of 6 points need more copies.

*Open:* a proof. (c) is the harder half: the value of X on level j must be compared with the values of its parts on all levels between. For finite labels the term of section 24 is proved to have the right rank [Lean]; a second test compares the two rules there: the same contents for a point 0 in all 46,948 cases with at most 5 points and labels 0 to 3, and in 3,940 with at most 4 points and labels 0, 1, 2, 4.

**For another agent:** *a value that should be a rank needs no ranks to be tested. Check that calls make it smaller and that the next smaller normal term is passed; a wrong rule fails on hydras with three or four points.*

## 35. Checks of the tenth climb

Lean: official build here of `RoadFootIndexSize`, in no root file, no sorry. Axioms of `size_lt`, `le_size`, `size_lim`, `size_countable`, `size_map`, `ex_fix`, `fix_ct` (printed on the T14): propext, Classical.choice, Quot.sound. Section 31 is corrected: the name ψ₀(Ω_κ) holds only up to λ.

## 36. The rule without a loop, and a proof [Lean for hydras with ground labels 0; other ground labels by hand]

### The rule

Notation of section 34. comb(V, m, e) = V ⊕ e if this is > m; else m if all children of m are ≥ e; else m ⊕ e.

> **v_j(S k(Z))**, for k ≥ j, with V = v_j(S), m = v_j(Z): let l be the least label ≥ j in S k(Z), and q = l + 1.
> - If q < k: let u = v_q(S k(Z)). The value is **max(u, comb(V, m, q(u)))**.
> - Otherwise it is comb(V, m, k(v_k(Z))).
>
> For k < j it is V ⊕ k(v_k(Z)). At the ground: `term`(S k(Z)) = comb(`term` S, `term` Z, 0(u)) with u = v_0(Z) for k = 0, u = v_0(S k(Z)) for k > 0.

It agrees with section 34 on 464,268 pairs (level, hydra) (`scratch/simple.py`). The recursion ends, since fewer labels of X are ≥ q than ≥ j. Below, X = S k(Z), X_j = v_j(X), and "level" means a label j. The *next level* after j is q as above, if q < k. *Last child* e_j: q(X_q) if there is a next level q, else k(Z_k).

### Lemmas

1. **Bound.** If V < r, m ≤ r and all children of r are ≥ e, then comb(V, m, e) ≤ r. If m < r and e′ < e, then comb(V, m, e′) < r. *Proof:* if a < r, look at the first place where they differ; all children of r there and before are ≥ e, so a ⊕ e ≤ r, and a ⊕ e′ < r. Also V < comb, m ≤ comb, and all children of comb(V, m, e) are ≥ e.
2. **Last child.** All children of X_j, j ≤ k, are ≥ e_j. *By levels:* e_q > e_j for the next level q.
3. **Higher levels are smaller:** j ≤ q gives X_q ≤ X_j. *By 1 and 2.* If X has no label in [j, q), then X_q = X_j.
4. **Contents.** For j ≤ q all of G_j(X_q) is ≤ X_j. *By induction on X and the levels:* what is reached in X_q comes from S_q, from Z_q, or is X_{q′} with q′ > q, or Z_k ≤ Z_j. **Hence X_j is normal, and G_j(X_j) < X_j**, for an element of G_j(X_j) is smaller in size, so it is not X_j. This is (a).
5. **More levels do no harm.** Any finite set of labels that contains those of X may be used for l. *By 1 to 3.* So two hydras can be compared with the same levels.
6. **Beginnings.** Every proper beginning of X_j is smaller than X′_j, if X′ comes from X by any change at the last leaf that leaves the points on the way.

### (c) Calls make the term smaller

*Outwards.* If Z′_l < Z_l on all levels l ≤ k, then (S k(Z′))_j < (S k(Z))_j on all levels j. By 1 and 2, on the levels from above: V, m′ and u′ are below the value for S k(Z), and e′ is below all its children.

*Leaf away, and copies.* S < S κ on all levels. For S k(Y κ) → S k(Y) … k(Y): each new copy adds something below e_j, use 1 again. It does not matter whether κ is 0.

*A smaller label.* Let D be the contents of the point where the call lands, or the whole hydra; D = A[T κ], all labels of A greater than i, i < κ; and D′ = A[T i(Y)], where Y is the same with fewer copies. For a part W = C[T κ] of D, C an inner part of A, let W′ = C[T i(Y)].

> **Claim.** On levels l > i: W′_l < W_l, whatever Y is. On levels l ≤ i: if Y_l < D_l for all l ≤ i, then **W′_l < D_l**.

*This is the statement that was missing:* on low levels W′ is compared with the whole D and not with W. The first half is "outwards", from T i(Y) and T κ, where i(·) is below all children of (T κ)_l. For the second half add i to the labels; so the next level q after l is ≤ i + 1.
- *Start,* T i(Y): T_l < D_l and Y_l < D_l. The last child is q(·) with q < i, smaller by induction on the levels, or i(Y_i) with Y_i < D_i. All children of D_l are ≥ q(D_q), or have a greater label.
- *Step,* S′ k′(W′) with k′ > i: S′_l and W′_l are < D_l. If q ≤ i, the last child is q(u′) with u′ < D_q, by the levels. If q = i + 1, use the first half at level q: u′ is smaller than the value of the part S′ k′(W), which stands in D, or in the contents of its last point.

Then D′_l < D_l for l ≤ i, by induction on the number of copies. The landing point has a label ≤ i, so it sees these levels only, and from there on it is "outwards". At the ground the same with one more level below 0. ∎

### (d) Each smaller normal sum is passed

*One comparison.* Let s < comb(V, m, q(x)), and let comb(V, m′, q(x′)) belong to a call. If s < m gives s < m′, and c < x gives c < x′ for the contents c of the q-children of s, then s < comb(V, m′, q(x′)). Where the value is m ⊕ e, use lemma 6 for the part of m that stays. So passing goes outwards, for s together with all its contents. Let s be normal and below the value.

- *Copies* (leaf 0): s has finitely many children; one copy more than that is enough.
- *Leaf i + 1, call with i.* First on level i. **If g < D_i and all of G_i(g) is < D_i, then g < D⁽ⁿ⁾_i for n > size of g.** By induction on the size: the elements of G_i(g) are passed one call earlier, and they are all that is compared with Y_i. An s with G_i(s) < s < D_i is such a g. Then the levels l < i from above: a q-child of s has contents c with G_q(c) < c, and c < W_q is passed by the level q.
- *Leaf of limit label κ.* **Take i < κ above all labels < κ in X and in s.** Then on the levels ≥ i the last child i(·) is above all children of s with labels < κ, already with one copy; on the levels below i as before. This is why a limit leaf needs no rule of its own.

∎ With (a), (c), (d) lane A's `RoadCrossRootFoothillPassValue.rank_eq` gives: **the rank of every hydra X, for calls with greatest reach, is the order type of the normal sums below `term` X**; by `RoadFootIndexReach` the same holds for all calls.

*Checked by program* (`scratch/lemmas.py`), hydras with at most 4 or 5 points: lemma 2 77,720 cases, 3 and 4 652,848 each, 6 2,335,060, first half of the claim 1,689,940, second half 645,120, comb increasing in all three places 400,000 random cases; 0 failures.

**In Lean** (`RoadFootIndexTerm`, `RoadFootIndexTermPass`, `RoadFootIndexTermRank`; axioms propext, Classical.choice, Quot.sound; labels from any well-order with least element, no restriction on the labels above the ground). *Limit of the Lean result: the points on the ground have the label 0* (`Gd`). The ground rule for other labels, comb(term S, term Z, 0(u)), is only by hand and program.

- `f Λ X j` is v_j(X), computed with a finite set Λ that contains the labels of X; `lev`: a larger Λ gives the same. `mono`, `good`, `nrm`: lemmas 3 and 4 and normality.
- `op_hi`, `op_lo`: the claim of (c). `fall`: (a) and (c), calls with greatest reach.
- `op_passA` (levels from i on), `op_passB` (levels up to i), `copies`, `low_ps`, `pass`: (d). One call is always enough.
- **`rank_term`: the rank of X, for all calls, is the order type of the normal sums below `term X`.** `rank_same`: it is the rank of the normal hydra `w (term X)`. `rank_lt`: R X < R Y ↔ term X < term Y.

The Lean definition was written from the rule above; it was not run against `simple.py`. The theorem does not depend on that.

**For another agent:** *if a value looks at several levels, do not compare a changed part with the same part before the change. On the levels that the new point can see, compare it with everything up to the place where the call lands.*
