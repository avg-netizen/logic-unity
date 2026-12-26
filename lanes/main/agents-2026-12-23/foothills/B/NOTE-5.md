# Foothills B, fifth round: how far back may one copy (12), and raising the copies (13)

Lane B, 26 December 2026. No safeguard stop. General systems only; no second row, no tapes. Module `RoadFootBack` (axioms propext, Classical.choice, Quot.sound). Read with `NOTE-4.md`.

## Verdict

1. **Outpost 12: yes, all runs end, for every k**, over every finite set of letters and over the natural numbers [Lean, `back_wf`, `back_wf_nat`]. Without a bound k this is false, already for two letters [Lean, `no_bound`].
2. **The ranks get no new ceiling from k** [hand]: over ℕ they stay below ε₀ for every k, as for k = 0. Over two letters they stay below ω^ω.
3. **Open:** infinitely many letters below one letter, for example ω+1. The proof does not reach this, and I have no counterexample.
4. **Outpost 13: raising alone does not break the ceiling Γ₀.** If one copies from the nearest smaller letter, the ranks over ℕ go from ε₀ up to φ_ω(0) and no further, and names exist [hand; values computed on 9,372 steps].
5. **The ceiling falls with raising and one more thing: reaching back over letters whose *jump* is large enough.** What has to be compared is no longer the letters but their jumps. This system is Buchholz's hydra in another writing, so it is known. The condition on the jumps cannot be dropped: two explicit runs without end [computed, checked by hand].

## 1. At most k letters not above the new one

    h t a  →  h (t b)…(t b),   b < a,   at most k letters ≤ b in t.

`back_wf`: letters from any partial order in which each letter has finitely many letters below it. t may be chosen freely within the bound at each step.

**Proof idea, usable elsewhere.**
1. *Last visits.* A run without end becomes ever longer. A last visit is a moment after which the word is always longer. The run leaves an infinite word x behind. Between two last visits x goes on periodically with t b, and at the next one a letter is smaller than the period says.
2. *Copies of copies.* So every late place of x is a copy of an earlier place, and the rest of x after the copy is lexicographically smaller than after the original. A place has only finitely many copies, because k is a bound and the letters are finitely many. By König's lemma there is an infinite line p₀, p₁, … in which each place is a copy of the one before.
3. *The limit.* The rests of x after p₀, p₁, … get smaller and change ever later. They have a limit y.
4. *y is again such a word.* A copy inside y that reaches back over the beginning of y would have at most k letters ≤ b in the whole part of y before it; this happens only finitely often.
5. *y needs fewer letters.* Some letter b is the new one at infinitely many steps of the line. The parts of x copied there have at most k letters ≤ b and get longer and longer. So y has at most k letters ≤ b, and a late part of y has none. Induction on the number of letters. ∎

My multiset argument from round 4 is not needed any more.

**Ranks [hand].**
* *Two letters, any k:* what a last letter can do depends only on the last k+1 blocks of letters 1. Blocks never grow, so there are finitely many situations; since all runs end, there is a longest chain of situations, of length c say. So a letter adds less than ω^(c+1), and all ranks are below ω^ω.
* *q letters:* the proof above uses, for fixed q, only sets that are arithmetical in the run, and q steps of induction carried out one by one. So ACA₀ proves "all runs end, for all k and all words" for each single q. A primitive recursive relation that ACA₀ proves well-founded has rank < ε₀ [standard]. So for each q there is one bound δ_q < ε₀ for all k. Every word over ℕ uses finitely many letters. Since k = 0 already reaches all towers ω^ω^…, the least bound over ℕ is ε₀ for every k.
* *Not known:* δ₃. For k = 0 it is ω^ω^ω.

So: reaching back a bounded number of letters costs the names (`NOTE-4.md`, section 2, already k = 1) but wins no height.

**The obstacle for infinitely many letters.** Steps 1 to 4 work over every well-order. In step 5 a late part of y avoids all letters ≤ b, but that can be repeated for ever, with b₀ < b₁ < b₂ < … below ω, say. One would need a line of copies along which the new letters are unbounded; each step from x to y gives only a line with one recurrent new letter. For k = 0 the value O of round 4 replaces step 5; for k ≥ 1 no such value is known.

*Computed before the proof* (`scratch/reach.cpp`): no word comes back, up to 5 letters, k ≤ 3, end parts of length 8 to 12. The program sees only repetitions, not growth: the control case without a bound shows nothing either.

## 2. Raising the copies

**Setting.** Words over ℕ, first letter 0. Last letter a > 0. Let p be the last letter < a (the *parent* of a), and a − p the *jump* of a. Choose c, either p or an ancestor of p, and

    h c t′ a  →  h (c t′) (c t′)+d (c t′)+2d …,    d = a − 1 − c.

So the new letter at the place of a is a − 1, as before, and what is copied is raised to fit. d = 0 is the primitive sequence system. a = 0 falls away.

**Raising is keeping the jumps.** Write a word as an ordered forest, the parent of a letter as above, each point labelled with its jump. Then a copy has the same labels as the original, only its top gets the label (jump of a) − 1 [hand; 39,024 cases computed, `scratch/raise.py`]. For jump 1 and c = p the copy stands beside p, with the label of p. So one letter at a time with raising is the same as a hydra whose points carry labels.

**Copy from the parent, c = p: the ceiling stays.** Value v of a forest, read from left to right; T is what stands to the left, S is what stands above the point:
* jump 1: v(T, S) = v(T) + ω^v(S);
* jump j+1, j ≥ 1: v(T, S) = φ_j(g + ω^v(S)), if φ_j(g) is the greatest value of φ_j that is ≤ v(T); if there is none, φ_j(−1 + ω^v(S)).

*Theorem [hand; that v falls and grows with the number of copies was computed for all words up to length 6 with letters ≤ 4].* The rank is v. A leaf with jump j+1 after T becomes T, (j)(T, (j)(T, …)). For j ≥ 2 the values are iterations of ξ ↦ φ_(j−1)(g + ω^ξ), so their limit is the next value of φ_j after v(T); for j = 1 they are iterations of ξ ↦ v(T) + ω^ξ, with the limit the next ε-number. A leaf with jump 1 copies its parent, which gives v(S)+1 in place of v(S). Everything else is continuity. ∎

| Word | Rank | Its calls |
|---|---|---|
| 0 2 | ε₀ | → 0 1 2 3 … |
| 0 2 2 | ε₁ | → 0 2 1 3 2 4 … |
| 0 3 | φ₂(0) | → 0 2 4 6 … |
| 0 n, n ≥ 2 | φ_(n−1)(0) | → 0 n−1 2(n−1) … |
| all words over ℕ | least bound φ_ω(0) | |

The formula gives names. Over an ordinal supply of jumps (at a limit jump take any smaller one; copies re-based on the new top) the same limits give φ_λ(0) for the word 0 λ, λ ≥ ω [hand, sketch]. **So Γ₀ is the ceiling again.** Raising by itself is worth about as much as going from letters n to letters ω^n without raising.

**Which condition replaces "t stays above b"?** For c = p nothing new is needed: t′ ≥ a > b holds by itself. To reach further back, compare jumps:

> *All ancestors of a that are passed over (from p up to, but without, c) have a jump ≥ the jump of a; and for jump 1 nothing is passed over.*

If c is the nearest ancestor with a smaller jump, this is the rule of Buchholz's hydra: a leaf with label u+1 looks for the first point below it with a label ≤ u, whose tree is copied onto the leaf with label u [memory: Buchholz 1987; not opened again]. Finite labels reach ψ₀(Ω_ω), far above Γ₀. In sequence form it is the "hyper primitive sequence system"; termination is proved there, and it is called an analogue of the pair sequences [source, only through a search result; the page was not opened]. **So the ceiling falls over ℕ already, with one letter at a time.**

**The condition is sharp.** Both violations give runs without end:
* jump 1, passing one point: 0 1ᵐ 2 → 0 1ᵐ | 1 2ᵐ, and taking letters away at the end gives 0 1ᵐ⁺¹ 2.
* jump 3, passing a point with jump 2, c = 0: 0 3 2 5 → 0 3 2 4 7 → 0 3 2 4 6 9 → … (each time after taking letters away at the end).

## The picture, after five rounds

| Copying | Ceiling over ℕ | Ceiling with an ordinal supply |
|---|---|---|
| copied letters above the new one | ε₀ | Γ₀ |
| up to k letters not above it | ε₀ | ? |
| raised, from the parent | φ_ω(0) | Γ₀ |
| raised, back over points with jump ≥ jump of a | ψ₀(Ω_ω) | beyond [memory] |
| further back | runs without end | |

**What this says about long ranks:** neither reach alone nor raising alone passes Γ₀. It needs a leaf that calls on a point which is not its parent, and labels that decide which one.

## Open

* **14.** Outpost 12 over infinitely many letters (ω+1 is the first case).
* **15.** One system with two kinds of leaves: where exactly between "parent" and "first smaller jump" does the ceiling fall? For example: passing over at most m points.

**Weak points.** Section 2 is by hand, without a second reader; the last two rows of the table rest on memory and search results.
