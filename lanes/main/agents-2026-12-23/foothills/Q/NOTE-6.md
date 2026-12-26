# Foothills Q, sixth climb: which of two words has the greater rank?

Lane C, 26 December 2026. No safeguard stop. Lane B's copying system on one row, no bound on the reach (`RoadFootWords`; forests: `RoadFootReachMono`). No tapes, no names of tapes. Kind = jump − 1; k(X) = a point of kind k with contents X; "row" = the children of a point, or the ground.

## Verdict

1. **Solved for all words and all jumps [Lean]**, module `RoadFootRowAll`. Every word X gets a value key(X), and rank X ≤ rank X′ exactly if key(X) ≤ key(X′), read child by child (kind first, then contents; a beginning is smaller). `rank_le_iff`: forests whose ground has only points of kind 0. `word_le_iff`: any two words that begin with 0, for `RoadFootWords.call` without limits. Usual three axioms, no hypothesis on termination left open (`ends`, from lane B's modules).
2. **A program**, `rows/rowrank.py`: the same order through a normal form nf(w).
3. **Kinds 0 and 1**: separate Lean module `RoadFootRowOrder` (`rank_le_iff`, `word_le_iff`), written first, and a proof by hand with the exact rank, rank 0(Z₁) … 0(Z_m) = ψ₀(V(Z₁)) + … + ψ₀(V(Z_m)), Buchholz's ψ₀ (section 3). The formula with ψ₀ is by hand only, no second reader; the Lean proofs use terms and no ordinals.
4. **Lane B's outpost 26 is false if "dominated by W" speaks of contents**; a condition on W′ itself passes all tests (section 4).

Use: `python3 rowrank.py "0 1 3 2" "0 2 1 2"` prints both normal forms and says which rank is greater.

## 1. The rule for kinds 0 and 1

Leaving out swallowed parts is not enough. A swallowed part can leave something behind.

*Adding.* V ⊕ e: take away the last children of V that are smaller than e, then put e behind.

*Contents of a kind-1 point:* children one after the other with ⊕.

*Contents of a kind-0 point, V(X):* children y one after the other, starting with the empty row. Let e be y in normal form, and K the greatest V(Z) of a point 0(Z) in y that is reached through kind-1 points only (y itself included).
* No such point, or K < V ⊕ e: the new value is V ⊕ e.
* Otherwise the old part is swallowed and K takes its place. The new value is K, if the first point with value K stands at the very end of y and the last child of K is at least e; else it is K ⊕ e.

*Examples* (words). 0 1 3 ≡ 0 2 (swallowed). 0 1 3 2 ≡ 0 2 1 3 2: here nothing is swallowed, the normal form is *longer*. 0 2 3 5 7 2 4 ≡ 0 2 4 2 4: the part 2 3 5 7 would vanish before 2 4 if one only absorbed, but it counts as a whole 2 4.

*All kinds, form used in Lean* (`rows/uniform.py`). Each row X has on each level j a value v_j(X), and s_j(X), the greatest v_j(Z) of a point j(Z) in X that is reached through greater kinds, with the note whether its first occurrence stands at the end. A last child y = k(Z) of S y counts on level j as the child e = k(v_k(Z)) if k ≤ j + 1, and as e = (j + 1)(v_(j+1)(S y)) if k ≥ j + 2: the whole row up to it, closed one level higher. Then the rule above with V = v_j(S), and K = what is seen on level j in y. key = v₁. So contents of a point of kind j only have children of kind at most j + 1, and every level looks like the case of kinds 0 and 1.

*All kinds, form of `rowrank.py`.* V_j is defined for each kind j. A child of kind ≥ j + 2 is first closed one level higher: R = V_(j+1)(row up to it). If all seen in it is below R, take R. Otherwise add (j + 1)(R) to the greatest contents seen. Without this step 0 3 4 7 3 gets a wrong place.

## 2. Tests

The conditions of `order_iff`: every call goes down; whatever is smaller lies at or below some call. The second is tested against the next smaller value among all words of the list.

| words | jumps ≤ | length ≤ | number | different ranks | not down | left out |
|---|---|---|---|---|---|---|
| all | 2 | 9 | 299,462 | 51,966 | 0 | 0 |
| all | 3 | 7 | 62,040 | 18,479 | 0 | 0 |
| all | 4 | 7 | 258,487 | 79,665 | 0 | 0 |
| all | 6 | 6 | 153,147 | 59,628 | 0 | 0 |
| forests, kinds 0, 1 | | 7 points | 17,361 | 2,763 | 0 | 0 |
| forests, kinds 0–2 | | 6 points | 16,332 | 3,087 | 0 | 0 |
| forests, kinds 0–3 | | 5 points | 5,101 | 1,346 | 0 | 0 |

Both forms give the same order on all words up to length 7 (jumps ≤ 3), 6 (≤ 4), 5 (≤ 6), and the Lean definition for kinds 0 and 1, written out in Python, agrees with nf on 52,787 words. A run with jumps ≤ 3 and length 8 ended for lack of memory (limit 4 GB) without a result.

At most 10 copies. Also about 287,000 random pairs of longer words (up to 14 letters, jumps up to 6): 0 failures. Three earlier versions of the rule were refuted by these tests, by words of 4 and 5 letters; so the tests do bite. A forest whose ground has points of kind ≥ 1 is not covered.

## 3. Proof for kinds 0 and 1 [hand]

**Setting.** Ordinals below ε_(Ω+1). o(row) = ordinary sum of its children, o(1(Z)) = ω^(Ω + o(Z)), o(0(Z)) = ψ₀(V(Z)). N = the ordinals γ whose countable parts ψ₀(g) all have g < γ (Buchholz's normal ones). Used from the source: ψ₀ maps N increasingly onto the additively principal ordinals below ψ₀(ε_(Ω+1)). V as in section 1, with + for ⊕.

At once: V(X y) ≥ V(X) + o(y); V(X) is at least all that is seen in X; V(X) ∈ N.

**Claim P(X).** The calls of 0(X) are rows R_n of points of kind 0, equal copies or a single one, with sums r_n < ψ₀(V(X)), and every principal ordinal below ψ₀(V(X)) is ≤ some r_n (X empty: R is empty). Then the ranks follow by induction, and since values fall, all runs end.

Fix X = P y. Write y as a chain of kind-1 points down to a place •, so y = y(R), R the row in this place. e(r) = o(y(R)) for r = o(R): strictly increasing, continuous, also at r = Ω. e(r) is principal. V₀ = V(P), W(r) = V₀ + e(r), K₀ = the greatest value seen in the fixed parts.

*(a) Last leaf of kind 0 in the lowest row, X = S 0.* V(X) = V(S) + 1. The calls are copies of 0(S). ∎

*(b) Last leaf of kind 0 in a kind-1 point, … 1(T 0).* The calls have 1(T) several times. K₀ stays, from the second copy on nothing seen stands at the end, and the sums ω^(Ω+o(T))·n reach ω^(Ω+o(T)+1). So V is W or K₀ + e for X and for its calls alike. ∎

*(c) Last leaf inside a point 0(Z) at the place •.* By P(Z), r_n rises to r = ψ₀(β), β = V(Z). Let K = max(K₀, β).
* K < W(r). Then V(X) = W(r). Below: K(r_n) ≥ W(r_n) means that K(r_n) agrees with V₀ in its terms ≥ e(r), so K(r_n) + e(r_n) < W(r). Cofinal: V(X_n) ≥ W(r_n).
* K ≥ W(r), β > K₀, last term of β ≥ e(r). Then V(X) = β. Below: W(r_n) < W(r) ≤ β and K(r_n) + e(r_n) < β, as e(r_n) is smaller than the last term of β. Cofinal: for g ∈ N, g < β, some r_n ≥ ψ₀(g), so g ≤ K(r_n) ≤ V(X_n).
* K ≥ W(r), β > K₀, last term of β < e(r). Then V(X) = β* + e(r), β* = the terms of β that are ≥ e(r). β* ∈ N: otherwise β* has a part ψ₀(g) with β* ≤ g < β; then g begins with β* and contains ψ₀(g) as a part, against g ∈ N. So K(r_n) ≥ β* from some n on; soon e(r_n) is greater than the rest of β, and then V(X_n) = β* + e(r_n).
* K ≥ W(r), β ≤ K₀. Then V(X) = K₀ + e(r) and V(X_n) = K₀ + e(r_n) for r_n > 0. ∎

*(d) Last leaf of kind 1 at the place •.* V(X) = B + e(Ω), with B = V₀ if K₀ < W(Ω), and B = K₀ otherwise. X₀ has nothing at •, X_(n+1) has 0(X_n) there. Put β_n = V(X_n).
* *Below.* If β < V(X), then V(X with 0(Z) at •, V(Z) = β) ≤ max(W(r), max(K₀, β) + e(r)) < B + e(Ω).
* *Lemma.* Let γ < B + e(Ω), and let all countable parts of γ be below a principal ρ. Then γ < B + e(ρ). (Go down the chain, comparing exponents.)
* So β_n < B + e(ψ₀(β_n)) ≤ β_(n+1), as β_n ∈ N: the values rise.
* *Cofinal.* Let γ ∈ N, γ < V(X). By induction on the length of γ each part ψ₀(g) has g ≤ some β_m, one m for all. So all parts are below ρ = ψ₀(β_(m+1)), and γ < B + e(ρ) ≤ β_(m+2). ∎

`rows/proofcheck.py` tests the steps (V normal, at least all that is seen, unchanged on normal rows, calls below and cofinal) on all 10,067 rows with at most 6 points: no failure.

**All kinds, in Lean.** The same proof on each level. New are: (1) `put_put`: two children, the second greater, count like the second alone, with what is seen in both; so copies of a point can be treated on a lower level as one growing child. (2) For a leaf of kind i + 1 the values on level i rise as in (d) (`go_i`); the first step needs a remark of its own, because the greatest part may stand at the very end of the row without the leaf. (3) Levels below i follow downwards from level i (`go_l`), levels above i only need "stays below" (`Bl`) and "terms with small parts stay below" (`Co`).

## 4. For lane B: rows that are smaller in every place

A place = a small forest with a hole for all contents of a point, other children may follow. Tested on all rows with ≤ 3 points (kinds 0–2) and ≤ 4 points (kinds 0, 1), places with ≤ 3 points around the hole, one run with 4.

* **Refuted:** "W′ < W child by child, and all contents that W′ holds in points of kind j are < W" does not give "no greater rank". W′ = 0(1 0), W = 1 0(0): the words 0 1 3 2 and 0 2 1 2 have the ranks ω^(ε₀·ω) > ω^(ε₀+ω). Also 1(2 0) against 2 1. Without falling rows even the order fails: 1 1(1) against 1(0).
* **(E), tested:** it does hold if no child in W and W′ is smaller than the next one, at all depths, and all that W′ holds in points of kind j (reached through kinds ≥ j) is smaller than **W′ itself**. W needs no condition of this sort.
* **(F), tested:** W′ is nowhere greater than W exactly if V_j(W′) ≤ V_j(W) for all kinds j. From left to right: no exception for rows of words; 18 for general forests, in a run with few places, reason not checked. From right to left: no exception at all.

(E) and (F) are not proved; `RoadFootRowAll` gives the comparison of whole words, not of rows in all places. Lane B has corrected its note and no longer needs outpost 26.

If "dominated" is meant for the point j(contents) and its rank, the counterexamples do not touch it.

## 5. For another agent

*When a big inner part swallows what stands before it, do not delete: put the contents of the big part in place of the old beginning, and go on adding. Two words are then compared like two numbers.*
