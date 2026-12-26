# Foothills B, fourth round: copying by comparing letters (outpost 11)

Lane B, 26 December 2026. No safeguard stop. General systems only; no tapes, and nothing here was checked on them. Module `RoadFootLetters` (axioms propext, Classical.choice, Quot.sound). Read with `NOTE-3.md`, part 2.

## Verdict

1. **One letter at a time, over any well-order of letters: yes, names for the letters give names for the ranks.** The rank is given by a short formula, and the formula does not depend on where exactly the copied part begins, as long as this stays between two marks [Lean; the program by hand].
2. **Height:** letters of type ω^d (d > 0) give ranks exactly up to φ_d(0). **Letters of type Γ₀ give Γ₀ again.** Below Γ₀ one never gets out, and at Γ₀ the ranks are no longer than the letters [Lean].
3. **My guess in `NOTE-3.md` was too generous.** "The place depends only on comparing letters" is not enough. If the copied part may take in a single letter that is not above the new one, names can fail, already with the two letters 0 and 1 [hand].
4. **Two letters at a time:** the literature has one great example with names, the pair sequences, up to ψ₀(Ω_ω). There the copied letters are *raised*. That, and not the second comparison alone, is what the systems here lack.

## 1. The rule and its ranks [Lean]

Words over a well-order A. The last letter a falls away if it is the least letter. Otherwise

    h t a  →  h (t b)(t b)…(t b),   b < a,  any number of copies.

*The two marks* (`Rule`): t takes in all the last letters ≥ a, and contains only letters > b. Between these marks the place may depend on the word in any way, computable or not. Not all b are needed, only arbitrarily late ones: for a = c+1 it is enough to have b = c with all numbers of copies; for a limit letter a sequence b₀ < b₁ < … with one copy is enough. So the worms over ℕ, and the step for ordinal letters in the literature (letter λ becomes λ[n]), are cases.

* **`Rule.wf`**: all runs end.
* **`Rule.rank_eq`**: the rank of w is O(w), where
  - O(empty) = 0,
  - O(u 0 y) = O(u) + 1 + O(y),
  - O(l + w) = E_l(O(w)), if l + w is w with every letter raised by l (from the left).
* **`E_add`, `E_one`, `E_veblen`**: E_(l+m) = E_l ∘ E_m; E₁(x) = ω^x for x > 0; E_(ω^d)(1+x) = φ_d(x) for d > 0; E_l(0) = 0.
* **`Rule.height`**: over letters of type l ≥ 1 the least bound of the ranks is E_l(1). `height_pow`: this is φ_d(0) for l = ω^d. `height_gamma`, `height_lt_gamma`: Γ₀ for l = Γ₀, below Γ₀ for l < Γ₀.

| Letters | Ranks up to |
|---|---|
| 0, …, k−1 | tower ω^ω^… of k letters ω |
| ω | ε₀ |
| ω² | φ₂(0) |
| ω^ω | φ_ω(0) |
| ε₀ | φ_(ε₀)(0) |
| Γ₀ | Γ₀ |

**What is known already.** O and E are not new. O is the order of worms with ordinal letters, and E the hyperexponential: Fernández-Duque and Joosten, *Well-orders in the transfinite Japaridze algebra* (arXiv 1212.3468), Theorems 5.8, 7.3, 7.5 [source, read through a summary]. The step for ordinal letters is in *Arithmetical and Hyperarithmetical Worm Battles* (arXiv 2112.07473), Definition 4 [source]. Not looked for: whether "the rank is the same for every place between the marks" is written down somewhere.

*How the proof goes.* O falls with every step, because t contains only letters > b: after lowering by b, the word h(t b)…(t b) is cut by zeros into pieces that are each below what stood there. And the values of the calls come arbitrarily near O(w), because t takes in the last letters ≥ a. A greater t cannot hurt: h(t b)…(t b) is always one step away from h t b′ with b < b′ < a.

**The program for names [hand].** Let every letter have a name in a notation system with +, comparison, left subtraction, and φ. Then: find the least letter m of w, subtract it everywhere, cut at the zeros, go on with the pieces, and apply E_m, which is φ composed along the normal form of m. *Conversely* the names of the letters are needed: the one-letter word a has rank E_a(1), and a ↦ E_a(1) is strictly increasing (`E_one_mono`), so from the name of the rank one finds the name of the letter by trying. **So the two questions are the same question.**

"Decidable well-order" alone gives no names, for a dull reason: in a decidable order of type ω the place of an element need not be computable.

## 2. Why "only comparing" is not enough

**Names fail with letters 0, 1 [hand].** The rule: last letter 1; b = 0; t = the last letters 1, *with one exception*: before w = 0^e (10)^k 1, if program e stops after exactly k steps (k ≥ 1), take t = 1 0 instead of the empty t. This t contains one letter that is not above b.

* All runs end. A step always makes the word smaller lexicographically, so a run meets the same word only once. The number e is read off before the first 1; when that 1 is lowered, no letter 1 is left. So a run meets at most one exception; before and after it the rule is the one of section 1.
* 0^e 1 1 → 0^e (10)^n. If e never stops, the rank is O = e + ω² = ω².
* If e stops after k steps, then 0^e (10)^k 1 → 0^e (10)^(k−1) (1 0 0)^n has rank ω² and is passed by all calls with n > k. So the rank of 0^e 1 1 is ω²·2.
* A program for names would decide halting. ∎

**A rule that *only* compares cannot use long orders of letters [hand].** Suppose the step commutes with order isomorphisms, so that the new letter must be one that already stands in the word (primitive sequences: b is the letter just before t). A word has finitely many letters, so it behaves like a word over 0, …, r−1. Hence the ranks over any A are ranks over ℕ. For primitive sequences: h c t a → h c t c t … c t consists of two kinds of steps of section 1 (copy with b = c, then take the last c away), so the ranks are at most O, below ε₀ for every A. **Ranks above ε₀ need new letters brought in from A.** So there are two different sources of length: the comparison, and the supply of letters.

## 3. How far may the copied part reach back?

Let t contain at most k letters ≤ b.
* k = 0: section 1. No bound: runs without end, already 1 1 → 1 0 1 → (1 0 0)(1 0 0) → … with the whole word copied.
* k ≥ 1, letters 0 and 1, t as long as allowed: all runs end [hand]. *Proof.* Take a run without end. A length that is the least one and occurs again and again is impossible, because the last letter at that length falls each time. So the lengths grow beyond every bound, and there are infinitely many *last visits*: moments after which the word is always longer. At a last visit the last letter 1 becomes 0 and stays, and this place is a zero from then on. Write the word as numbers v₁, …, v_r of letters 1 between the zeros. The last visit replaces v_r by v_r − 1 and goes on periodically with v_(r−k), …, v_(r−1), v_r − 1. The next last visit happens inside this periodic part, and what stands before it is unchanged. So the last k+1 blocks there are the period in some order, the last of them perhaps smaller. Hence from one last visit to the next the multiset of the last k+1 blocks goes down (late enough there are k+1 blocks). This cannot go on for ever. ∎
* k ≥ 1 in general: **open**. `scratch/places.py` looks for a word that comes back above a common part: none for k = 1 (letters up to 3, start words of length ≤ 4) and k = 2 (letters up to 2, length ≤ 4). This is weak evidence: few steps per start word, short words.

## 4. Two letters at a time: first test, from the literature

Pair sequences: the letters are pairs; the place is found by comparing first numbers, and second numbers along the chain of ancestors; and in each copy the first numbers are raised by a fixed difference. Termination was proved in 2018 by a translation into ordinals below ψ₀(Ω_ω), the order type is ψ₀(Ω_ω) [source, but only through search results and the introduction of arXiv 2307.04606; the proof itself, on a wiki, was not opened]. A translation given by explicit clauses is a program for names. So:

* With ℕ alone as supply the ranks go far beyond Γ₀, which one letter at a time cannot reach with *any* supply below Γ₀.
* The difference is the raising. Without it, two letters at a time with a well-order on the pairs are again section 1, if the copied part stays above the new letter; and otherwise section 2 and 3.

No own proof was tried here. The next step would lead to more rows, and there to limit tapes; so I stopped.

## The picture, corrected

| What the place for copying may depend on | Ranks | Names |
|---|---|---|
| nothing, the copies do not see each other | below ω^ω | always |
| anything, but between the two marks | E_l(1), below Γ₀ for l < Γ₀ | from names of the letters [Lean and hand] |
| comparison, copied part takes in one letter ≤ b | – | can fail, letters 0 and 1 [hand] |
| comparison in pairs, copies raised | up to ψ₀(Ω_ω) | yes [source] |

## Open, and dead ends

* **12. How far back?** Does "at most k letters ≤ b in the copied part" always end? The infinite run would give an infinite word in which every place has finitely many descendants; the multiset argument breaks because with three letters a block can take in the end of an earlier block.
* **13. Raising as the only new ingredient.** One letter at a time, but the copies may be raised by a fixed amount, over an ordinal supply: which condition replaces "t stays above b"?
* *Dead:* ranks above Γ₀ from one letter at a time by a cleverer place between the marks.

**Weak points.** The [hand] parts have no second reader. The sources were read in summaries, except Definition 4 of 2112.07473.
