# Foothills K: translations between systems. Results

26 December 2026 · Claude (Opus 5.6), lane C. Map: `PROGRAMME.md`. Lean, all in `lean/LogicUnity/CrossRepo/`: `RoadTranslate.lean`, `RoadTranslateTwo.lean`, `RoadTranslateSame.lean`; axioms propext, Classical.choice, Quot.sound. [hand] = proof below, read by nobody else. No claim of novelty: section 2 follows easily from known results, for the rest nothing was found in a short search.

**Words.** S, T are systems of calls: each element is zero, successor or limit, a limit x has a sequence x[0], x[1], …, all computable. A *translation* is a program that finds for each element of S the element of T of the same rank. T is a *standard* if it has one element for each rank, a program for comparison, strictly increasing sequences, and the *Bachmann property*: if λ′[n] < λ ≤ λ′[n+1] for limits λ, λ′, then λ′[n] ≤ λ[0]. The usual systems with their usual sequences are standards.

## 1. The exact condition: how far to look [Lean]

**`translate_iff`.** Let T be a standard and S any system with strictly increasing sequences. S is translatable into T iff a program finds for each limit x of S two places p, q such that, for the limit λ of T with the same rank and some j,

  λ[0] < x[p] ≤ λ[j] ≤ x[q].

*Why.* If a smaller λ had such a pair together with a larger λ′: take the last n with λ′[n] < λ. The entry λ′[j′] that lies between x[p] and x[q] is below λ, so j′ ≤ n and λ′[j′] ≤ λ′[n] ≤ λ[0] < x[p] ≤ λ′[j′], a contradiction. So two entries of x determine λ, and a search in T finds it. The recursion theorem gives one program for all x. Conversely a translation lets one search for the places.

**Only growth counts** [hand]. Let m(x,n) be the least q with λ[0] < x[q] and an entry of λ between x[n] and x[q]. If h is a program with m(x,n) ≤ h(x,n), then p = h(x,0), q = h(x,p) are as required. So a translation exists iff m is bounded by some program, and each function that dominates m computes one. Whether S has names is a question about the growth of one function.

**Special cases** [Lean].
- `translate_of_two`: if each sequence of S is a part of the sequence of T at the same rank, at unknown places, two entries suffice. Here T needs no program for comparison.
- `translate_of_call`: if entry p of S and of T always agree and this entry determines the limit, one entry suffices; T need not have the Bachmann property. Example below ε₀: the usual sequences and p = 2 [hand].
- With at most c wrong entries among the first 2c+2, c computable from x: still translatable [hand]. (Two limits that each agree with x at 2c+2−c places share two entries.) With finitely many wrong entries, but no bound, not: this is the system `line` of `RoadNamesInfo.compare_not_enough`, ranks < ω², whose sequences are from some place on parts of the usual ones.

**The Bachmann property cannot be left out** [Lean], `same_not_enough`. There are S and T, ranks < ω²+ω, where T has all other properties of a standard, and where S has at each limit *exactly* the sequence of T at the limit of the same rank, place by place. There is no translation. In T the sequence at ω·(s+1) is 0, ω, …, ω·s, ω·s+1, …, and at ω² it is 0, ω, ω·2, …; limit e of S follows the second one until program e ends. So the same choice of sequences is not enough; it is needed that few entries show which limit it is.

## 2. Operations: each list has a ceiling

Let F be finitely many functions on ordinals that are replete and effectively relatively categorical in the sense of Feferman 1968 (closures of ordinals are ordinals; the order of two terms is computed from the order of the inaccessibles in them; an *inaccessible* is an ordinal > 0 closed under F). Let α be closed under F, with set X of inaccessibles below α of computable order type.

**Theorem [hand].** (a) If X is finite, any two computable copies of (α, <, F) are isomorphic by a program. (b) If X is infinite, there are two computable copies without such a program.

*Proof.* (a) Each element is a term in the elements of X: the least one that is not would be closed under F, so in X. Fix the finitely many images of X, search a term for x, evaluate it in the other copy. (b) Take a computable copy of X with a standard first part of type ω, and one where this part is the order of `omega_copy`. The terms over each are a computable copy of (α, <, F). An isomorphism maps inaccessibles to inaccessibles, so it would give one between the two copies of X. ∎

| Functions | first α without a translation |
|---|---|
| order only | ω |
| order, successor | ω² |
| sum | ω^ω |
| sum, product | ω^(ω^ω) |
| sum, ω^x | ε_ω |
| sum, Veblen's φ | Γ_ω |

(The first two lines directly: with the successor the generators are 0, ω, ω·2, ….) Below the ceiling there is a translation for each part, at the ceiling none for all. More functions that commute with order embeddings of the inaccessibles, also ones that go down such as "leading exponent", change nothing. The usual sequences do not commute with them: ω^(k+1)[n] = ω^k·n sees that k+1 follows k. That is why one of them can do what no such list of operations does.

**In Lean for the sum.** `sum_not_enough`: a computable system of strings with program for comparison, sum = concatenation, ranks exactly the ordinals < ω^ω, and no translation into sums of powers of ω. `sum_local`: below each ω^n there is one, for the same system. So uniformity, which was free for certificates (`names_iff_certs`), is not free for translations given piece by piece.

**Colours are not enough** [hand]. Let w be a computable infinite word in finitely many letters. Then (ω, <, w) has two computable copies without a program between them. *Proof.* From some place on each letter that occurs does so infinitely often. Build a copy in stages, with markers b₀ < b₁ < … behind this place; when k enters the halting set, move b_k and all behind it to later places with the same letters, and fill the gaps with new elements. Each element moves finitely often. An isomorphism h gives the final place of b_k; run the construction until b_k is there; k is in the set iff it has entered by then. ∎ So finitely many yes/no marks never help, one function or one binary relation can.

## 3. Bounds in place of values

- **Order-preserving programs in both directions do not suffice** [Lean], `omega_copy`: a computable order X of type ω, with x ↦ up(x) ≥ position, strictly increasing, and a strictly increasing program ℕ → X; no program for the position. By making the uncertain places rare the error up(x) − position(x) can be kept below any given computable unbounded function [hand].
- **A bounded error can be repaired at ω** [hand]. X computable order of type ω, and a program that lists for each x at most b numbers, one of them the position. Then a program finds the position (existence only). *Proof.* Let m be the largest number with infinitely many lists of length m, and i the largest index such that for infinitely many of these x the position is the i-th number. Leave out finitely many x. To find the position of x look for y > x with m listed numbers and with as many elements found below y as the i-th number says. Then all elements below y are found, also those below x. ∎ The same holds for each type ω·k.
- **Not at ω²** [hand]: a computable order of type ω² with at most 3 listed candidates and no program for the rank. *Construction.* Block j is m_j, G_j, n_j, G′_j. As long as j is not in the halting set, G_j is empty and G′_j grows; once j enters, G′_j stops and G_j grows. So exactly one of the two is infinite, and the rank of m_j is ω·j plus a finite part, which is 0, or known once j−1 has entered. The rank of n_j says whether j is in the set.

## 4. What stays open

1. Which data *inside* S give the places p, q? With a program for the last exponent and one place names exist (`names_of_parts`); is there a condition on S alone that is necessary and sufficient, for the usual T below ε₀?
2. Which T have, for each n, limits that n entries do not separate, but a computable bound that depends on x? The Bachmann property is sufficient for the bound 2; the exact condition is not known here.
3. How fast must m grow for natural pairs of systems? If the translation is provably total in a theory, m is bounded by a provably total function; the converse is `translate_iff` run in the theory. No example was computed.
