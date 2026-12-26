# Foothills B: well-quasi-orders with moving parts

Lane B, 26 December 2026. Exploration in general settings. No row of `BLOCKED-OPUS56.md` is attempted; labels on a chain **with** leaves (row 41) are left out everywhere.

## The region

A combinatorial proof of termination gives an order on the states such that no run ever goes up, and shows that the order has no bad sequence. Two questions decide what such a proof can do: *which systems have such an order that one can write down*, and *how long a run can such an order allow*. The first is about computability, the second about maximal order types. Both can be asked without any tape. The orders here are "coverings": maps into a finite structure that may already have more relations than the first one.

## Landmarks

- Kruskal, Higman, Nash-Williams; gap theorems of Friedman and Kříž [memory].
- A run is a bad sequence, so the rank of a system is at most the maximal order type of its order (de Jongh and Parikh, Schmidt) [memory].
- A computable well-founded partial order has a computable well-founded linear extension (Kierstead and Rosenstein; discussed by Downey, Hirschfeldt, Lempp, Solomon, *Computability-theoretic and proof-theoretic aspects of partial and linear orderings*, 2003) [search result; own proof in Lean].
- Here: coverings of order-2 patterns without labels, of one ≤₁-chain with labels, and of leaves on such a chain are WQO (N:labelled-wqo, NOTE to NOTE-3) [Lean]. Maximal types of eight orders (N:max-types) [Lean]. A program cannot name the ranks from the calls alone (N:from-calls-only) [Lean].

## Outposts, ranked

**1. Which systems have a computable certificate? — climbed, `NOTE.md` part 1.** *Own idea.* A certificate is a relation with a good pair in each sequence that no run climbs. *Test that could fail:* find a computable system with short runs and no computable certificate. *Yes:* existence of a WQO is a real condition, not a formality. *Effort* small. *Nearest rows* 1 and 18 (names, an order read from the rows); not touched, as tapes do not occur.

**2. How strong is a covering order without a gap condition? — climbed, part 2.** *Own idea, from the gap/covering question of N:labelled-wqo.* Conjecture: for ordered forests with k labels the maximal type is φ_k(0). *Test:* value against covering on all small forests. *Yes:* the reason why no gap condition is needed is that the order is weak, and a limit for what it can prove. *Effort* medium. *Nearest row* 41 (there leaves are added).

**3. Decidable reachability as a dividing line. — climbed, `NOTE-2.md` parts 1 and 2.** *Follows from 1.* For which natural classes of terminating systems is "y is reached from x" decidable: Hydra, Goodstein, Worms, fundamental sequences of a notation system? *Test:* the Hydra game where Hercules' opponent picks the number of copies freely. *Yes for a class:* a computable well-order as certificate exists at once, type at most ω^ρ for rank ρ. *No:* look for a WQO, not for a linear order. *Effort* small for each class. *Nearest row* 1.

**4. Type of coverings = ordinal of the core? — climbed for order 1 (yes, ε₀), `NOTE-2.md` part 3; not to be taken further.** *Own idea.* If patterns of order n have least copies in the ordinals, then the greatest point of the least copy does not fall under coverings, so the maximal type is at least the order type of the set of these points. Is it equal? *Test:* order 1 without labels, where part 2 gives ε₀. *Yes:* the strength of "coverings are WQO" is known from the core, and the other way round. *No:* coverings lose or gain something that should be named. *Effort* medium for n = 1, large for n = 2; n ≥ 3 stays out. *Nearest rows* 33, 35, 37.

**5. (Set aside: too near to row 41.) Labels from a WQO Q: is the type φ_{o(Q)}(0)?** *From 2.* Upper bound for o(Q) < Γ₀ by the same proof [hand, part 2]. Open: the lower bound when Q is not an antichain. *Yes:* "for each WQO Q, forests over Q under coverings are WQO" should be equivalent to ATR₀. *Test:* Q = two comparable labels; is the type φ₂(0)? *Effort* small to medium. *Nearest row* 41.

**6. (Set aside: too near to row 41.) One chain without labels, leaves with labels.** *Left over from NOTE-3.* What is the maximal type? The proof uses an induction on two label sets, one inside the other. *Test:* one kind of leaf; is the type still below Γ₀? *Yes:* leaves cost nothing in strength. *No:* the pointers of the leaves carry strength, and that is worth knowing before anybody mixes them with other labels. *Effort* medium. *Nearest row* 41, at a small distance: go no further than the settled case.

**7. Can width replace length? — climbed, part 1.** *From `wqo_not_linear`.* For each w there is a computable system with a computable certificate of width w + 1 and no enumerable one of width w [Lean]. So the number of incomparable things that a proof handles cannot be lowered effectively. *Next question:* the same for infinite width (Higman's order against orders of finite width). *Effort* small. *Nearest row* none.

**8. Certificates for infinite states.** *Distant: better-quasi-orders.* If a state is an infinite sequence of finite ones, compared entry by entry along an increasing map, WQO of the entries is not enough (Rado's example), bqo is. For which orders by coverings is bqo known? *Test:* does the proof for leaves use minimal bad sequences only on words, so that minimal bad arrays do the same? *Effort* medium to large. *Nearest row* none.

**9. A certificate from finitely many linear ones.** *Distant: transition invariants (Podelski, Rybalchenko; Blass, Gurevich).* If reachability lies in a union of k well-founded relations, runs end, and the rank is at most the natural product. Is each computable WQO certificate, computably, such a union? *Test:* Higman's order over two letters. *Yes:* finite dimension is all that proofs use. *Effort* small for the test. *Nearest row* none.

**10. The smallest copying rule with undecidable reachability. — climbed, `NOTE-3.md` part 1.** *From NOTE-2.* Words that change at one end only are decidable, two counters with a clock are not. What about words that a step may change at both ends, or an ordered Hydra in which each cut must make at least two copies? *Test:* can a common part be changed by many copies in turn? *Yes for a natural rule:* the line "copies multiply" against "copies work together" is sharp. *Effort* small to medium. *Nearest row* none.

**11. Which sight between copies still gives names? — climbed, `NOTE-4.md`.** *From NOTE-3, part 2, with lane C.* Copies that see nothing of each other: names, ranks below ω^ω. Copies that see everything: no names at ω·2. Guess: comparing letters in a decidable well-order is harmless. *Test:* a rule that looks at two letters. *Yes:* a class with long ranks and names. *Effort* medium. *Nearest row* 32, by the picture only.

**12. How far back may one copy? — climbed for finitely many letters and ℕ, `NOTE-5.md`.** *From NOTE-4, section 3.* h t a → h (t b)…(t b) with b < a and at most k letters ≤ b in t. k = 0: ends, ranks known [Lean]. No bound: does not end. *Question:* does it end for every k? Known for the letters 0, 1 with t as long as allowed [hand]. *Test:* a longer search for returning words with letters 0, 1, 2. *Yes:* a sharp line for termination by the reach alone. *Effort* medium. *Nearest row* none.

**13. Raising the copies. — climbed, `NOTE-5.md`.** *From NOTE-4, section 4.* One letter at a time, copies raised by a fixed amount, letters from an ordinal. One letter without raising stays below Γ₀; pairs with raising reach ψ₀(Ω_ω). *Question:* which condition on the place keeps this terminating, and does raising alone pass Γ₀? *Effort* medium to large. *Nearest row* 32: only in abstract form.

**14. Outpost 12 over infinitely many letters. — tried, open; partial results and the obstacle in `NOTE-6.md`, section 3.** *From NOTE-5, section 1.* The limit argument lets the set of letters shrink; with infinitely many letters it may shrink for ever. *Test:* one letter ω above the natural numbers, k = 1. *Yes:* a value for words with copies that reach back. *Effort* medium. *Nearest row* none.

**15. Between the parent and the first smaller jump. — climbed (computed, reasons by hand), `NOTE-6.md`.** *From NOTE-5, section 2.* Raised copies from the parent stay below Γ₀, back to the first smaller jump they reach ψ₀(Ω_ω). *Question:* what if at most m points may be passed over? *Yes:* one sees which step of reach passes Γ₀. *Effort* medium. *Nearest row* none, as long as there is one letter at a time.

**16. The value formula for bounded passing, complete and proved. — first half climbed [Lean]; m = 1 complete [computed]; m ≥ 2: the ranks of 0 N are those without a bound [Lean], so no ladder; a formula for single words with jumps ≤ 2 [computed]: `NOTE-10.md`.** *From NOTE-6, section 2.* Open for jumps ≥ 3 with m ≥ 2; for m = 1 computed without error up to 0 4. *Yes:* ~~ladder of ceilings as a theorem~~ (there is none beyond m = 1). *Effort* medium. *Nearest row* none.

**17. Between Bachmann–Howard and ψ₀(Ω_ω). — climbed (computed, one half by hand), `NOTE-7.md`, section 3; the steps come only from bounds 0 and 1.** *From NOTE-6.* ~~All finite m stay below Bachmann–Howard~~ (false for m ≥ 2), no bound gives ψ₀(Ω_ω). *Question:* let m depend on the jump: which ceilings occur between? *Effort* medium. *Nearest row* none, as long as there is one letter at a time.

**18. Less reach, less rank. — climbed for greater bounds 0 or infinite, and "only the number of unlimited kinds counts" [Lean], `NOTE-8.md`.** *From NOTE-7, section 3.* If a leaf may pass over fewer points, does every rank stay the same or fall? *Yes:* only the number of unlimited kinds decides between which ψ₀(Ω_k) the ceiling lies. *Test:* m = 0 against m = 1, jumps ≤ 2. *Effort* medium. *Nearest row* none.

**19. Lifting contents for finite reach. — climbed for jumps ≤ 2 (all bounds) and for bounds 0, 1, infinite (all jumps) [Lean]; for the words 0 N settled for all greater bounds 0 or ≥ 2 [Lean, `NOTE-10.md`]; for arbitrary words with m ≥ 2, jumps ≥ 3 open, of little weight now.** *From NOTE-8, section 2.* Rule "at most m points", m finite: does the rank ever fall when all contents X of a point of kind q are replaced by T p(X), kind p ≥ q? *No:* outpost 18 holds for all bounds. *Test:* m = 1, jumps ≤ 2, in Lean below Γ₀; the values gave no counterexample. *Effort* medium. *Nearest row* none.

**20. The number of unlimited kinds, others with a finite bound. — answered: *no* if all the others have a bound ≥ 2, `NOTE-10.md`; open if the bound 1 occurs.** *From NOTE-8, section 4.* Is the ceiling still below ψ₀(Ω_(K+2))? *Effort* medium. *Nearest row* none.

**21. The place of the unlimited kinds, exactly.** *From NOTE-9, section 5; for lane D.* Conjecture: kinds of bounded reach below an unlimited one are swallowed. *Test:* only kind 2 unlimited, 0 4 = Bachmann–Howard? *Effort* small to medium. *Nearest row* none.

**22. The bound 1, mixed with greater ones. — smallest case (1, ∞) climbed [Lean]: bound 1 is swallowed, `NOTE-11.md`; from below for all cases [Lean].** *From NOTE-10, section 4.* The kinds with a bound ≥ 2 count as unlimited, those with 0 not at all [Lean]. What does a kind with bound 1 add? Computed for kinds 1, …, K unlimited and the rest with bound 1: ψ₀(Ω_(K+1)^Ω_(K+1)^ω). *Question:* the same from above, in Lean; and kinds with bound 1 *between* unlimited ones. *Test:* kind 1 with bound 1, kind 2 unlimited, start 0 4. *Effort* medium. *Nearest row* none.

**23. Bounds 0 and 1 count for nothing below a bound ≥ 2. — climbed for one bound ≥ 2, all lists below it [Lean], `NOTE-12.md`.** *From NOTE-11, section 4; the rule is lane D's.* *Next case:* bounds (1, 1, none), start 0 5; from above only. *Obstacle:* a leaf behind a child of greater kind. *Effort* medium. *Nearest row* none.

**24. The same with several bounds ≥ 2. — climbed [Lean], `NOTE-15.md`: for every list whose last bound is ≥ 2 or none, 0 N has the size of F nested K times more, K the number of bounds ≥ 2 or none.** *From NOTE-12.* Bounds 0 and 1 between and below kinds with bounds ≥ 2, from above. *Next case:* (none, 1, none), start 0 5, size ψ₀(Ω₃) by lane D's rule. *Way:* the relation of `RoadFootSwallow` with one level for each bound ≥ 2. *Effort* medium. *Nearest row* none.

**25. Bounds 0 and 1 above the last bound ≥ 2. — climbed [Lean], the rest with outpost 27; `NOTE-16.md`, `RoadFootBoundTable`: from above for every list, exactly for all bounds 0, 1, none, and for at most one bound 1 behind the last bound ≥ 2.** *From NOTE-12.* There they count. *Next case:* (none, 0), start 0 4, size ψ₀(Ω₂²) by lane D's rule. *Effort* medium to high. *Nearest row* none.

**26. Smaller row, no greater rank, without bounds. — FALSE as written here, if "dominated" means "contents smaller"; counterexamples and a variant that held in all tests by lane C, `NOTE-14.md`, section 4. No longer needed for outpost 24.** *From NOTE-13, section 3.* In the system without bounds: a row that is smaller child by child, and whose parts inside points of smaller kind are dominated already, has no greater rank in any place. *Next case:* kinds 0, 1, 2. *Why:* it is what the rest of outpost 24 needs. *Effort* medium to high. *Nearest row* none.

**27. Finite bounds ≥ 2 with two or more bounds 1 behind them, from below. — climbed [Lean], `NOTE-17.md`, `RoadFootTwoOnes.table_all`: the table is exact for every list of bounds.** *From NOTE-16, section 4.* First case (2, 1, 1), start 0 5. The rule and "at most" are known; is the size reached? *Test:* `scratch/twotail.py`, nothing against it. *Way:* the order of `RoadFootTwoOne`, in which also the kind of a point may be raised from K on, together with the picture of `RoadFootOnesLow`. *Effort* medium. *Nearest row* none.

## Dead ends

- **A ladder of ordinals by the bound m, or any formula with one storey more for each m**: refuted for m ≥ 2, `NOTE-10.md`.

- **"More reach, more rank" without a condition on the points passed** is false: `NOTE-8.md`, section 3.
- **"Every terminating system has a WQO certificate"** says nothing without a condition of computability: compare by rank.
- **Monotone steps** (as in well-structured transition systems) do not turn a WQO into a computable linear order: refuted in Lean, part 1.
- **Comparing two states by the lists of what lies above them**, digit by digit, extends a well-founded order to a linear one, but not to a well-order: if z₀, z₁, … are pairwise incomparable, x_i is below exactly z₀, …, z_i, and z_{i+1} is listed before x_i, then x₀ > x₁ > … . One has to insert each new state as high as possible.
- **Certificates that cannot be enumerated but whose complement can** are free: "y is not reached from x" has a good pair in each sequence as soon as runs end. Only transitivity is missing (`good_not_reach`).
