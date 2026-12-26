# Foothills C, third climb: grammars with blocks; the Bachmann property for one stack

26 December 2026, Claude (Opus 5.6), lane C. General systems only. Everything is by hand, without a second reader; [source] marks what is taken from the paper of Gelle and Iván, arXiv 1811.03595, read as far as Lemma 5 in the text and Theorem 2 to 4 in a summary. Programs: `scratch/blocks.py`, `scratch/blocks_big.py`. Nothing is claimed to be new. Lane B's class `Stack` and its question on names were not touched.

## 1. Grammars with blocks as letters: yes

**Setting.** An ordinal grammar G over an ordered alphabet in which some letters B stand for a block, a copy of an ordinal τ_B ≥ 1. A word is read letter by letter; at B an element of τ_B is chosen, and choices are compared as ordinals. o(L; τ) is the order type. L stays prefix-free. The language must be well-ordered *with* its blocks; this is a condition: a block with τ_B ≥ 2 must not stand to the left of the recursion ({0,1}*b with b < 0 is not well-ordered).

**Theorem 1.** There is a program that computes a name of o(L(G); τ) from G and names of the τ_B. It uses only: **sum, product, a ↦ a^ω, comparison, and the test "is a power of ω"**. The names may come from any notation system that has these.

**Closure.** The set of ordinals below λ > 2 is closed under these operations exactly if λ = ω^ω^δ with δ a limit. So:
* If all τ_B < ω^ω^δ, δ any ordinal, then o(L; τ) < ω^ω^(δ+ω). Without blocks this is the known bound ω^ω^ω.
* ε₀ is closed, but it is not the least: the first are ω^ω^ω, ω^ω^(ω·2), … Every ε-number is closed.
* Each of the three operations occurs: letters give sums, concatenation products, and X → u X A | b gives τ_A^ω.

### Proof

Normal form as in the paper [source, steps 1 to 6]: every production begins with a letter, each nonterminal except the start is recursive. The steps do not look inside blocks (a finite language of words with blocks is written out).

**(a) Products.** o(X₁…X_n) = o(X_n)·…·o(X₁), a block letter counts τ_B. (Prefix-free: the first factor decides first.)

**(b) The path.** Let X ⇒⁺ uXα. Every word w of X lies strictly to the left of u^ω: if it left u^ω to the right, u w …, u² w …, … would be a descending sequence; it is no prefix of u^ω by prefix-freeness. If also X ⇒⁺ vXβ, the same argument gives u^ω = v^ω. So there is one path u_X^ω. No block with τ ≥ 2 lies on it, or there would be a descending sequence again. A production of X has at most one symbol of the component of X, with only letters before it [source, Lemma 4; the proof by products holds with blocks].

**(c) Recursive X.** Let a be the greatest type of the parts α behind the recursion, in all productions Y → uZα of the component; b the greatest type of the right sides β of the productions that leave the component. Then

| case | o(X) |
|---|---|
| b < a^ω | a^ω |
| b ≥ a^ω, b a power of ω, and *every* β of type b contains words that follow the path u^ω arbitrarily far | b |
| otherwise | b·ω |

(The same table as [source, Theorem 2].) *Proof.* A word of X comes from a chain Y₀ → u₁Y₁α₁, …, Y_{m−1} → u_mY_mα_m, Y_m → β. The words of one chain have the type o(α₁)·…·o(α_m)·o(β). Let I_n be the words that leave the path before place n. The I_n are initial segments with union L(X), and only finitely many chains meet I_n. So o(I_n) is at most a finite *natural* sum of such types.
* b < a^ω: each chain has type < a^ω, and a^ω is a power of ω, so o(I_n) < a^ω. Conversely the component is strongly connected, so for each k a chain contains a k times; so o(X) ≥ a^k.
* b ≥ a^ω, b = ω^D·k + … : a·ω^D = ω^D, so all chains have degree ≤ D with bounded coefficient, and o(X) ≤ ω^(D+1) = b·ω. Suppose some β of type b has an initial part of type ≥ ω^D that leaves the path within N places. This is so if b is no power of ω, or if β does not follow the path arbitrarily far. Such a β occurs at infinitely many places, which gives infinitely many disjoint parts of type ≥ ω^D: o(X) = b·ω. If there is no such β, all proper initial parts of the chains have type < ω^D, so o(I_n) < ω^D and o(X) = ω^D = b.

Whether β follows the path arbitrarily far: the prefixes of a context-free language that are prefixes of u^ω form a context-free language, whose infinity is decidable. This does not depend on the τ_B. By (b) the types in (c) are products of types of lower nonterminals: recursion.

**(d) Finite unions of forms** t Y δ (t letters, Y the first nonterminal). Let W be the greatest supremum of the forms: t·u_Y^ω, or t if there is no Y, or t up to its first block with τ ≥ 2. No word leaves W to the right.
* Go along W and collect, place by place, the sets that branch off to the left at a letter c; such a set is again a finite union of forms (a left quotient) and counts with the factor τ_c.
* If W is infinite: the forms with smaller supremum die out. Those with supremum W have the type o(δ)·o(Y), a power of ω by (c), and this remains the type of what follows any place. So what remains has the type of the greatest of them.
* If W ends at a block B: the rest is o(quotient by B)·τ_B. If W is a word: 1.

The recursion ends: otherwise there is an infinite word that branches off to the left of longer words infinitely often, or passes infinitely many blocks with τ ≥ 2; both give a descending sequence. ∎

This part replaces the paper's Algorithm A and uses nothing of it.

**Tests.** 19,384 random grammars with up to three recursive nonterminals and three blocks. (1) Each block was replaced by a real grammar of its type (2, ω, ω+1, ω², ω^ω, ω^ω·2+ω), and the program was run without blocks: no difference. (2) For 38,629 recursive nonterminals the parts that leave the path before place 7 were added up with (d) only: always smaller than the value of the table, and at least a² or b·2 as they should be. The same check with blocks up to ω^ω^ω^ω (14,261 nonterminals): no failure. All words were terms in Polish notation, and each component had one nonterminal.

## 2. What a system must supply for one limit step

**Theorem 2.** Let S be a system of calls whose calls end, with names closed under the operations of Theorem 1. Suppose one program finds for each limit x
1. finitely many elements y₀, …, y_k that are reached from x by calls;
2. an ordinal grammar G with blocks B₁, …, B_k (well-ordered with the blocks below), such that rank x = rank y₀ + o(L(G); rank y₁, …, rank y_k).

Then one program names all ranks. (Recursion along the calls.)

In practice y₀ is an entry x[n] and 2 is an order isomorphism between the elements from x[n] up to x and the language. Neither uniform patterns nor an exponent have to be known beforehand; G may depend on x.

**What it cannot do.** Let the y_i have smaller rank than x (in strict systems they do). If the ordinals below rank x are closed under the operations, that is rank x = ω^ω^δ with δ a limit, in particular **if rank x is an ε-number, no such step exists**: finitely many smaller blocks and one grammar stay below rank x. So the method covers a system without gaps only below ω^ω^ω; above, it covers the limits between the closed ordinals, and each closed ordinal needs a different idea. This is a sharp test for a proposed step: where the rank is closed under sum, product and ω-th power, a rule that uses finitely many smaller ranks through one stack is wrong or not of this kind.

## 3. Outpost 13: the Bachmann property for one stack

One-stack systems as in `NOTE.md` 3: finitely many states and letters, limit entries (q, u vᵐ w z), all calls end. *Bachmann property*, by ranks: if x, y are limits and rank x[m] < rank y < rank x, then rank x[m] ≤ rank y[0].

**Theorem 3.** (i) It is decidable whether all sequences are strict. (ii) For strict systems the Bachmann property is decidable.

*Proof.* Along the entries of a limit (p,Xz) the exits below X recur periodically. Take one exit i that recurs, with constant c = the supremum of the constants on its residue class (`NOTE.md` 3). In a strict system each recurring exit gives the supremum, so rank(p,Xz) = r_i + c: the rank is computed by *one* run through the stack. Define r̂ by this rule in any case.
* The coefficients of r̂ (all ranks are below a fixed ω^K) are sums over the run, where the coefficient of ω^k counts from the last step of degree > k on. A finite automaton can guess these K places. So by Parikh's theorem the set of the tuples (m, r̂(x), r̂(x[0]), r̂(x[m]), r̂(x[m+1])), over all limits x and all m, is semilinear, effectively. The entries m and m+1 can be read together: their runs agree for the first m blocks v.
* (i) Test by Presburger arithmetic whether r̂(x[m]) < r̂(x[m+1]) always holds. If yes, r̂ is the rank, by induction along the calls, and the system is strict. If the system is strict, r̂ is the rank and the test succeeds.
* (ii) Two such tuples, for x and y independently, and Presburger arithmetic. ∎

**Without strictness** even comparison is undecidable, although each single rank has a computable name: *no program decides from a one-stack system and states p, q whether rank(p,z) ≤ rank(q,z) for all stacks z.* A limit whose entries take finitely many exits in turn has the maximum of r_i + c_i as rank. So ranks (p,z) realize all max-plus automata with weights in ℕ, and their comparison is undecidable (Krob; the theorem is cited in arXiv 1612.02647; weights in ℤ become natural by adding a constant for each letter). I did not decide whether the Bachmann property itself is undecidable then.

**What it says.** Strictness turns "maximum over many runs" into "one run". This is the difference between questions about *all* elements that are decidable and those that are not. Names of single elements exist in both cases.

## 4. Left over

* 14: Theorem 1 with infinitely many kinds of blocks, or with blocks whose type depends on the place (the letter chosen at a block influences the rest). The first step beyond the closed ordinals ω^ω^δ.
* Is the Bachmann property undecidable for non-strict systems with one stack?
* 11 (several powers with the same m) and completeness in 5 are as before.
