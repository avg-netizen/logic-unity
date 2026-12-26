# Foothills C, fourth climb: what one letter knows of the earlier ones

26 December 2026, Claude (Opus 5.6), lane C. General systems only. Lean: `RoadInfluence` (official build passed; imports mathlib only; axioms propext, Classical.choice, Quot.sound). [hand]: no second reader. Nothing is claimed to be new. Read with `NOTE-3.md` and `../B/NOTE-3.md`.

## Verdict

1. **One number measures the influence:** the rank ρ of "a letter was taken that is smaller than another possible one". The length of any well-ordered set of words lies between ρ and one exponential of ρ [Lean]. How complicated the influence is plays no part.
2. **The weakest influence that passes the closed ordinals ω^ω^δ** is a chain of comparisons with the letter before: "not greater than the last one". One step takes τ to ω^τ. A fixed number of comparisons is not enough.
3. **An ε-number is never reached from outside.** With fewer than ε₀ letters, ε₀ is reached only if ρ itself is at least ε₀ [Lean]. The way to get this is comparison with *words of the same language* (Cantor normal forms).
4. **Names:** for marked chains the type is computable from the names. In general ρ says nothing about names: there is a language with finitely many letters, ρ ≤ 3 and type ω² whose places no program finds [hand].

## 1. The common theorem [Lean]

L is any set of words. After each beginning p the possible next letters are ordered in type ≤ τ; the order may depend on p. Words are compared at the first difference; a beginning comes before its prolongations. w *leaves* v if w prolongs v and the last letter of w is not the greatest one possible at its place.

* **`leave_wf`, `lower`.** If L is well-ordered, "leaves" is well-founded, and its rank satisfies ρ ≤ length of L.
* **`upper`.** If "leaves" is well-founded with rank ρ at the empty word, the length of L is at most ((1+τ)·ω)^(ρ+1).

*Idea.* From v there is only one way to go on without leaving. So a word is given by the first place n where it leaves, the letter there, and the rest: ω·τ choices, then a smaller ρ.

So **ρ ≤ length ≤ ((1+τ)·ω)^(ρ+1)**, for every language whatever.

* **`influence`, `eps_closed`.** If ε is an ε-number, τ < ε and ρ < ε, then L is shorter than ε.
* In the same way, if τ < ω^ω^ω and ρ < ω^ω, then L is shorter than ω^ω^ω [hand: ω^ω is closed under products]. So to pass the first closed ordinal ρ ≥ ω^ω is necessary, and the chain below shows that ρ = ω^ω is enough.
* **`closed_iff`.** The ordinals below λ > 2 are closed under products and ω-th powers exactly if λ = ω^ω^δ with δ a limit. (This is the claim of `NOTE-3.md` 1.)

**Lane B's stack systems are a case [hand].** Let x be a word in a nested stack system in B's sense whose runs end at the empty word. The words reached from x are ordered by reachability. A run loses letters only from the end, so it passes through every beginning that it keeps. Hence for different letters a, b after p: p b s is reached from p a r exactly if p b is reached from p a. So this order is an order at the first difference, with an order of the letters that depends on p, and rank x is its length (`rank_bij`). Therefore

**ρ(x) ≤ rank x ≤ ((1+τ)·ω)^(ρ(x)+1), and with finitely many letters rank x ≤ ω^(ρ(x)+1).**

It is the same border seen from two sides: B asks what a copy knows of the copies before it, here a letter of the letters before it, and ρ measures both.

## 2. Kinds of influence

| A letter from a block τ may depend on the earlier ones by | length | passes ω^ω^δ? | names |
|---|---|---|---|
| nothing, or a state from a finite set, or one stack (`NOTE-3.md`) | sums, products, τ^ω | no | yes |
| a fixed number of comparisons ("≤ the third letter") | as in the first row | no | open in general |
| **a chain**: each letter ≤ the last one | **ω^τ** (strictly smaller: 2^τ) | **yes** | yes |
| k chains inside each other | k-fold exponential | yes, up to the next ε-number | yes |
| a chain of words of the same language | next ε-number | yes | yes, see 3 |
| comparison in any computable well-founded relation ≺ on the letters | between rank(≺) and one exponential of it | any size | no in general (`names_fail`, `compare_not_enough`) |

*The chain.* The falling sequences ξ₁ ≥ … ≥ ξ_k from τ, in lexicographic order, a beginning first, are the normal forms ω^ξ₁ + … + ω^ξ_k, in their order.

*Rising chains do not occur*: 1, 01, 001, … is a descending sequence. Well-ordering forces the comparison to go down.

*A fixed number of comparisons.* Leave the conditions out: the language only gets larger. If it is still well-ordered, it is one of `NOTE-3.md`, and the length stays below the next closed ordinal. For a chain, leaving the condition out destroys the well-order ({0,1}* is none). **So an influence matters exactly when the order needs it to be a well-order.**

*Worms.* With letters below k the standard words are chains inside each other, one level for each letter; the ranks go up to a tower of height k [B, from memory: Beklemishev]. By 1, ρ goes up to a tower of height k − 1 at least. So there the sight is as long as the ranks, up to one exponential.

## 3. Chain grammars: the type from the names [hand]

Add to the grammars with blocks a new kind of symbol D(Y): "(", then words w₁ ≥ w₂ ≥ … ≥ w_k of L(Y), then ")". Here ")" is smaller than all letters, and "(" marks the beginning.

**Theorem.** Let L(G) be well-ordered. The type is computable from G and the names of the blocks.
* *No nonterminal comes back through D.* Then D(Y) is a block of type ω^{o(Y)}: L(Y) is prefix-free, so the words of D(Y) are compared as sequences. Theorem 1 of `NOTE-3.md` applies, from the inside outwards. Operations: +, ·, a^ω, **ω^a**. The closed ordinals are now the ε-numbers.
* *X comes back through D.* Then all of its component have the same type o(X) ≥ ω^{o(X)}, an ε-number. It is the least ε-number greater than the types of the parts without the component. New operation: **next ε-number**. Closed are then the limits of ε-numbers.

*Second case, sketch.* Lower bound: a part of type σ without the component and the part D(X) follow one another, or one is a factor behind the other. With D(X) first the type would be ω^{o(X)} + … > o(X); so o(X) ≥ σ + ω^{o(X)} > σ. Upper bound: by induction on the length of w, the words before w have a type below that ε-number. They split off from w at finitely many places. A part that splits off cannot contain a fresh, unbounded copy of D(X): it would have a type ≥ o(X), while w comes after it. So it is built by the operations from lower types and from chains bounded by proper parts of w. ∎

*What is not covered:* chains without the mark "(" inside unions, where words from different productions lie between each other; comparison of words of two different nonterminals; whether well-orderedness is decidable for these grammars.

## 4. What this says for a limit step

* A step that uses finitely many smaller ranks can pass the closed ordinals ω^ω^δ if it may use a chain, and only then. At an ε-number even chains do not help, unless the chain runs through elements of the system itself.
* **A test for a proposed system.** Before one looks for names, look for ρ: at how many places in a row, one below the other, can a standard word take less than the greatest possible letter? Up to one exponential this *is* the rank. If this relation can be mapped, by a program, into named ordinals, all ranks have named upper bounds. If the rank is an ε-number, the mapping must already go into names up to that number: the influence contains the whole difficulty, and the words add nothing.

## 5. Left over

* *Answered on the way:* names for ρ do not give names for the type [hand]. In the language of `NOTE-2.md`, Theorem 3 (words 1^e 0 1^i 0 and 1^e 0 2 h 1^i 0, h the finished computation for e), a word leaves at most three times: at the first 0, at the letter behind it, at the last 0. So ρ ≤ 3, and the number of leaves still possible is a computable bound. Yet the places decide halting. So ρ governs the *size* of ranks, and what governs *names* is whether a program sees which letters are possible.
* Lane B's question on worms with other decidable orders of the letters: 1 gives bounds only.
* 11 and completeness in 5 as before; 10 waits for the user.
