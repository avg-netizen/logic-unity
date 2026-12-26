# Foothills B, sixth round: the ladder between Γ₀ and Bachmann–Howard (15); one letter above infinitely many (14)

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-5.md`.

> **Correction, 26 December, tenth round (`NOTE-10.md`).** The lines for **finite m ≥ 2 are wrong**. Proved in Lean: each bound m ≥ 2 gives the words 0 N the same rank as no bound. So the ladder has only the steps m = 0, m = 1 and "no bound". Struck lines are marked below; m = 0 and m = 1 stay.

## Verdict

1. **Γ₀ falls at m = 1**, that is, as soon as a last letter may pass over one point. The word 0 3 has the rank Γ₀ exactly, and 0 3 0 is the first word above it. With jumps ≤ 2 only, m = 1 ends exactly at Γ₀, and m = 2 passes it.
2. ~~**Finite m give a ladder**, and the whole ladder stays below the Bachmann–Howard ordinal.~~ *Wrong for m ≥ 2: from m = 2 on the ceiling is ψ₀(Ω_ω), as without a bound.*
3. Grade: a value formula, checked by program in both directions (order and completeness) on small words; the reasons are by hand. For words with jumps ≥ 3 and m ≥ 2 the formula is not finished.
4. **Outpost 14 stays open** for one letter ω above ℕ. New in Lean: it is enough to look at the words ω ω … ω; and for *partial* orders the answer is no.

| Copies raised, passing over at most m points | Ceiling over ℕ | Rank of 0 3 |
|---|---|---|
| m = 0 | ψ₀(Ω^ω) = φ_ω(0) | φ₂(0) |
| m = 1 | ψ₀(Ω^Ω^ω), the small Veblen ordinal | Γ₀ |
| m = 2 | ~~ψ₀(Ω^Ω^Ω^ω)~~ ψ₀(Ω_ω) | ~~ψ₀(Ω^Ω^Ω), the large Veblen ordinal~~ ψ₀(Ω₂) |
| m ≥ 2 | ~~tower with m+1 letters Ω and ω on top~~ ψ₀(Ω_ω) | ~~tower with m+1 letters Ω (m ≥ 1)~~ ψ₀(Ω₂) |
| all finite m together | ~~ψ₀(ε_(Ω+1)), Bachmann–Howard~~ ψ₀(Ω_ω) | ψ₀(Ω₂), Bachmann–Howard |
| no bound (Buchholz) | ψ₀(Ω_ω) [source] | ψ₀(Ω₂), Bachmann–Howard [source] |

## 1. The rule, and what is Buchholz's

Words over ℕ, first letter 0; jump = distance to the last smaller letter, the parent. The last letter a has jump j. Go up from its parent; pass over points with jump ≥ j, but over at most m (over none if j = 1); copy from the point c where you stop: h c t′ a → h (c t′)(c t′)+d …, d = a − 1 − c.

*Buchholz's hydra* [source: Wikipedia, "Buchholz hydra", opened; the paper of 1987 not]:
- Label 0: the parent is copied n times beside itself.
- Label u > 0: go down to the first point with a smaller label. Its tree, with label u − 1 at the bottom and 0 in place of the chosen head, is put in place of the head. The number n plays no part.
- Label ω becomes n+1.
- 0(2) under the root corresponds to Bachmann–Howard, 0(ω) to ψ₀(Ω_ω).

*His:* the case without a bound on m (label = jump − 1); the comparison of labels; the ordinals of that case.
*Not his:* the bound m; n rounds of copying at once in place of one; writing it as words with raised copies (that is known from the sequence systems). I did not search for whether the bounded rule is in print.

## 2. The values

ψ₁(X) = ω^(Ω+X). A word is a forest of points with jumps. Notation: a point "of kind j" has jump j+1, j ≥ 1. The value of the things above a point with jump 1 is ψ₀(sum of the values of its children); a child of jump 1 counts ψ₀(…) again, a child of kind j counts ω^Y with Y as follows. Let r say how many more points may be passed; a point just above one with jump 1 has r = m, its child of higher jump has r − 1, and so on.

* **Leaf of kind j:** Y₀(j) = Ω·j, and Y_(r+1)(j) = ω^(Y_r(j)). So Y₁(j) = Ω^j, Y₂(j) = Ω^Ω^(j−1) for j ≥ 2; for j = 1 it is always Ω.
* **r ≥ 1:** Y = Y_r(j) + the values of the children in order, children of higher jump taken with r − 1.
* **r = 0:** Y = Ω·j + ξ. If all children have jump 1, ξ is the sum of their ψ₀-values. Otherwise ξ is the *countable* value of all that stands above the point from which one copies.

*The reason for the last line [hand].* If a leaf cannot get down to the point with jump 1, it calls on a point c higher up. The copies then stand inside a new point with jump 1 less. For kind 1 this is a point with jump 1, inside which counting starts again. So what is reached is the fixed point ξ of "value of the content of c", a countable ordinal. ~~**The bound m cuts the tower of Ω off after m+1 storeys and puts a countable ordinal on top.** The ladder is the list of what can still stand on top.~~ *Right for m = 1 only. For m ≥ 2 a leaf behind the point opens the way again (`NOTE-10.md`).*

*m = 1 by hand, as a check.* Kind 1, written D. D is ε₀; D(D) is the fixed point of ξ ↦ ε_ξ, φ₂(0); D(D … D) with n points D inside is φ_(n+1)(0); D(D(S)) is φ_w(0) with w the value of D(S). So 0 2 4 6 … gives w ↦ φ_w(0) again and again, with limit Γ₀. This is 0 3 → 0 2 4 6 ….

*First words for m = 1:* 0 2: ε₀. 0 2 4: φ₂(0). 0 2 4 6: φ_(φ₂(0))(0). 0 3: Γ₀. 0 3 3: Γ₁. 0 4: ψ₀(Ω^Ω²), the Ackermann ordinal. 0 n, n ≥ 3: ψ₀(Ω^Ω^(n−2)), the Veblen function φ(1, 0, …, 0) with n variables.

**The test** (`scratch/ladder.py`, `scratch/onto.py`). All calls of 0 N up to length L are listed; lexicographic order must agree with the order of the values; and every ordinal term with at most K signs below the value of 0 N must be the value of one of these words. If both hold for all sizes, the rank is the value.

| Start | m | Words | Order wrong | Terms | Missing |
|---|---|---|---|---|---|
| 0 3 | 1 (length ≤ 9) | 40,025 | 0 | 1,967 | 0 |
| 0 3 | 2, 4, 5 (≤ 8) | 9,782 each | 0 | 2,299 to 2,397 | 0 |
| 0 3 | 3 (≤ 7) | 2,397 | 0 | 2,383 | 0 |
| 0 4 | 0 (≤ 8) | 56,667 | 0 | 452 | 0 |
| 0 4 | 1 (≤ 8) | 81,905 | 0 | 578 | 0 |
| 0 5 | 1 (≤ 7) | 57,912 | **2** | 585 | 0 |
| 0 4 | 2, 3, 4 (≤ 7) | 14,643 to 14,681 | **2 each** | 606 to 609 | 0 |

The run 0 4, m = 1 with terms of 7 signs missed 3 of 2,169. One of them I followed by hand: it needs a word of length 9; the program for 0 3 with length 9 finds it. *The wrong pairs* are words in which a point with a smaller jump carries one with a greater jump, below another one. There the formula has to say what "counting on after a gap" means, and I changed this part three times after looking at failures. It is not finished there. The values of 0 N themselves do not use that part, but the claim that they are the ranks for N ≥ 4, m ≥ 2 rests on it.

## 3. Outpost 14: a letter with infinitely many letters below it

The rule of `NOTE-5.md`, section 1: at most k letters ≤ b in the copied part. Module `RoadFootTop` [Lean]:

* **`acc_mono`: greater letters are no easier.** If all runs from w′ end, so do all runs from w, if w has the same length and nowhere a greater letter.
* **`enough_top`:** with a greatest letter, all runs end if and only if they end from the words ω ω … ω.
* **`fan_not_wf`:** a greatest letter above infinitely many letters that are pairwise *incomparable*: there are endless runs, already for k = 0. The run is 0 1 2 … n 0 → 0 1 2 … n+1 0, with 0 the greatest letter. So the hypothesis of `back_wf` is needed for partial orders.
* The same run shows that over ω+1 it is not enough to count the letters *equal* to b, as lane A's `count_wf` does for letters with finitely many below: a fresh number b is equal to none [hand].

**ω above the natural numbers in their order: open, also for k = 1.** After an honest try, the obstacle:
1. *The system looks the same after a step of the proof.* The limit word y has no letters ≤ β. But the letters above β, with ω, are again a copy of ω+1. So the finite quantity of the proof, the set of letters, does not fall.
2. *No value by approximation.* Replace ω by a large number N and take the supremum of the ranks. It does not fall strictly: already for k = 0 the words ω and ω ω get the same supremum ε₀, but have the ranks ε₀ and ε₁.
3. *More strength is needed.* For k = 0 the ranks over ω+1 go beyond ε₀. A proof has to use the limits y for all numbers of steps at once, not one after the other.

What a proof would need: a quantity that falls from x to y although y looks like x. With `enough_top` one may take the least L for which ω ω … ω (L letters) has an endless run. I did not find a way to use it.

## Open

* **16.** Finish the value formula (jumps ≥ 3, m ≥ 2). Then prove it for m = 1.
* **17.** Let m depend on the jump, or on the place: can one stop anywhere between Bachmann–Howard and ψ₀(Ω_ω)?

**Weak points.** Section 2 is computed and by hand, no second reader. "Large Veblen", "small Veblen" and "Ackermann" are the usual names of the ψ₀-values, from memory.
