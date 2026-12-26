# Foothills C, first climbs: what information gives names

26 December 2026, Claude (Opus 5.6), lane C. General systems of calls; nothing here is about tapes. Map: `PROGRAMME.md`. Lean: `RoadNamesInfo` (official build passed; axioms propext, Classical.choice, Quot.sound). "By hand" marks what is not in Lean and was read by nobody else.

## Limits

* The programs of 2(b) and 2(c) exist, but the proof does not show them (finite bases are chosen).
* Section 3 (stack systems) and section 4 are by hand; the program of section 3 was tested on random systems whose letters are strictly ordered.
* No statement about novelty. The literature was read in abstracts only.

## 1. Certificates are programs, and two data suffice [Lean]

* **`names_iff_certs`.** For any class of elements: there is a program for names exactly if there is a computably enumerable relation C(x,i) that is sound ("then i names the rank of x") and that settles every element. So: if each *single* equation "the rank of x is i" has a proof in one fixed sound theory with enumerable axioms, a program exists. No uniform method has to be found. Conversely, where no program exists, every such theory leaves a true equation open.
* **`names_of_parts`.** It is enough to find, for each limit x, the last exponent e of the rank and a place n with rank x = rank(entry n) + ω^e.
  - `exponent_not_enough`: a system with last exponent always 1 and no program (ranks ≤ ω·2).
  - `place_not_enough`: a system with place always 0 and no program (rank ω or ω²).

## 2. Order and comparison [Lean]

* (a) **`compare_not_enough`.** One fixed system `line`: ranks below ω², strict sequences with the Bachmann property, a program that compares any two ranks, and still no program for the ranks. In other words: a computable well-order of type ω² with a computable Bachmann system of fundamental sequences may have uncomputable positions.
* (b) **`names_of_wqo`.** If the rank is monotone for some decidable well-quasi-order, then for each k a program names the ranks below ω·k.
* (c) `names_of_compare`: the same if a program compares ranks. So a comparison moves the threshold from ω·2 to ω² exactly.
* With a computable list of elements of all ranks in question ("standards"), a comparison does give names, by section 1: compare with the list until it fits.

## 3. One stack: always a program. Three counters or two stacks: none [by hand; tested]

**Stack system**: finitely many states and letters. An element is (p,z), a state and a stack. (p,ε) is zero. For each state p and top letter X there is one rule, for all z below:
zero; copy (p,Xz) → (q,uz); successor (p,Xz) → (q,uz); limit with entries (q, u vᵐ w z).

**Theorem.** There is one program that decides from the rules whether all calls end, and then gives for each element the normal form of its rank. All ranks are below ω^ω, and every ordinal below ω^ω occurs.

*Proof.* 1. Let (z,0) with rank 0 be a further exit. While the stack below X is not touched, the rank of (p,Xz) is a function of the ranks r_i of (i,z), i a state: it is max over some exits i of r_i + c_i. This form is kept:
* by composition: x ↦ x+c is monotone, so it commutes with finite maxima; (r_i + d) + c = r_i + (d+c);
* by successors: max(r_i+c_i)+1 = max(r_i+c_i+1);
* by the limit: the entries are max over the paths q → j₀ → … → j_m → i through u, vᵐ, w of r_i + (sum of constants along the path, from the bottom to the top). The supremum over m commutes with the finite maximum over i, and r + sup A = sup(r+A) for A not empty. So c_i is the supremum of the sums over a *regular language* of words in finitely many ordinals.
2. *Such a supremum is computable.* Let the constants be below ω^ω, L not empty, K the largest degree of a non-zero constant used in L (none: the supremum is 0). Constants of degree K are ω^K·n_a + a'. Let N(s) be the sum of the n_a in the word s. If N is not bounded on L (a loop contains a letter of degree K), the supremum is ω^(K+1). Otherwise let N be its maximum. A sum with N(s) < N is below ω^K·N. In a sum with N(s) = N everything before the last letter a of degree K is absorbed as far as it is smaller, so the sum is ω^K·N + a' + (sum of the tail after a). The tails form a regular language with smaller degrees: recursion. The supremum is ω^K·N + max over the last letters a of (a' + supremum over the tails).
3. The recursion for the c_i goes down along "(q,Y) can come to the top before X is popped". An endless call exists exactly if some (p,X) leads to a stack (p,Xz') before X is popped (take the moments after which the stack never gets lower; two of them have the same state and top letter). This is reachability in stack systems, hence decidable. If it does not happen, the recursion ends.
4. X₀: successor, pop; X_{k+1}: limit with entries X_kᵐ. Then X_k adds ω^k, and all ordinals below ω^ω occur. ∎

*Test* (`scratch/stack.py`): the program against a direct recursion by the rules, with the suprema read off from 15 entries; 41,515 random systems with up to 3 states and 4 letters, 249,090 elements, no difference; normal forms up to degree 3.

**No program for three counters.** Take a counter machine with two counters whose halting problem is undecidable (Minsky), and a third counter c as a clock.
* (q,a,b,c), q not the final state: zero if c = 0; otherwise successor of the next configuration with clock c-1.
* Final state: successor with clock c-1; at c = 0 a copy of a limit element Ω of rank ω (entries: count down from m).
* Start S(a,b): limit with entries (q₀,a,b,m).

Entry m has rank m if the machine does not end within m steps, else ω+m. So the rank of S(a,b) is ω or ω·2, and a name decides halting. Each rule looks at the state and at "zero or not" of the counters. Two stacks simulate three counters, with copies in between.

**Meaning.** Small local rules do not help; what helps is that only one end of the word is active. Not done: two counters; limits whose entries contain several powers vᵐ, v'ᵐ (same m) in one stack; stacks of stacks (there the entries may copy a whole stack; ranks go beyond ω^ω).

## 4. How far names are from computable [by hand]

Systems with strict sequences; ranks as in the rules.
* **Below ω²**: {(x,q) : rank x ≥ ω·(q+1)} is computably enumerable (q = 0: some limit is reached by the fixed path of calls; q+1: some entry of that limit has rank ≥ ω·(q+1)). So names below ω² can be *learned in the limit*: the guess for the coefficient of ω only goes up, and at most (true coefficient − 1) times. A bound on the number of changes that is reached gives the name.
* **At ω²** this ends: let entry m of x_e have rank ω·|W_e,m| + m. The rank is ω² if W_e is infinite, otherwise ω·(|W_e|+1). Infinity of W_e is Π₂-complete, so not even a limit of guesses finds the names of ranks ≤ ω².
* **Above**: {rank ≥ ω²·k} is Π₂ₖ, {rank ≥ ω²·k + ω·(q+1)} is Σ₂ₖ₊₁ (the same induction). So 2k+1 jumps suffice for ranks below ω²·(k+1). Completeness for k ≥ 2 was not proved.
* **Degrees**: for ranks ≤ ω·2 the names are as hard as {x : rank x ≥ ω·2}, a c.e. set, and every c.e. degree occurs (put "e has been enumerated by step m" for "program e has ended"). So there is no dichotomy between "computable" and "as hard as the halting problem".

## 5. Names from two plays [by hand; tested]

Let ω^(k+1)[n] = ω^k·n, and let ℓ_n(α) be the length of the play from α < ω^ω with fixed answer n. Then ω^k has length 1+n+…+n^k, so for α = Σ a_k ω^k: ℓ_n(α) = Σ b_j n^j with b_j = Σ_{k≥j} a_k. As all b_j ≤ b₀ = ℓ₀(α), the digits of ℓ_n(α) to the base n = ℓ₀(α)+1 are the b_j. **Two plays, the second chosen after the first, determine α.** No fixed finite set of answers does it: add a multiple of ∏(n−i) to a large falling sequence b. (Test: `scratch/plays.py`, 117 names.) Open: do finitely many plays suffice below ε₀?
