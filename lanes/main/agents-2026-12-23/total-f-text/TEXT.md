# Two unprovability results on Qi's Laver patterns

Written by a language model (Claude, Opus 5.6) for the user of a private project. **Draft of 25 December 2026. It has not been sent to anyone**; the user decides whether it goes out. No person outside the project has read the proofs.

For proof theorists, and for readers who know Laver tables or the notation systems of the googology community (Bashicu matrices). No knowledge of either is assumed: tapes and matrices are defined in full, and small values can be computed by hand.

**Grades.** [Lean]: checked by Lean 4 in our library, axioms `propext`, `Classical.choice`, `Quot.sound`. [Lean, sandbox]: the same, but the proof also uses Lean code of other authors, which we compiled; we read its definitions, not its proofs. [computation]: by program. [literature]: quoted. [memory]: a reference that we have not looked up.

## 1. The results

R. Qi's *basic Laver patterns* (here: **tapes**) are finite lists of finite rows of numbers. They record how finitely many elementary embeddings move finitely many critical points. Qi defines a computable partial function f(p, m) on tapes p and numbers m > 0, and a rank r(p), an ordinal, for some tapes. With f he proves lower bounds for the growth of Laver tables. He also shows that f, on an explicit sequence of tapes q_n, outgrows every computable function whose totality is provable in Peano arithmetic: 2^{f(q_n, n)} eventually dominates all of them ([Q], Theorem 3.23). So Peano arithmetic does not prove that f is total. The results here are of the same kind, for a much stronger theory: Z₂, full second-order arithmetic.

*How the two statements are written as sentences.* Number the tapes in any way: every tape has at least one number.

- **"f is total"**: a sentence ∀e ∀m ∃w Q(e, m, w), where Q is a bounded formula that *gives a value of f*: if e is a number of the tape T, m > 0 and Q(e, m, w) holds, then f(T, m) is defined and at most w.
- **"Every tape has a rank"**: a sentence Min(φ), "every non-empty set of numbers has an element x such that φ(y, x) for no y in the set". Here φ is an arithmetical formula whose relation *contains the calls*: if e is a number of the tape T, and T′ is called from T in the recursion for the rank (section 3), then φ(e′, e) holds for some number e′ of T′.

> **(a)** No sentence ∀e ∀m ∃w Q(e, m, w) of this kind is derivable from Z₂ together with all true Π⁰₁ sentences: whatever the numbering, and for every bounded Q that gives a value of f. [Lean, sandbox: `total_not_provable`]
>
> **(b)** There is an explicit sequence of tapes R₁, R₂, … (R_K has 4K+6 rows), each of which has a rank. The supremum of these ranks is |Z₂|, the proof-theoretic ordinal of Z₂. [Lean, sandbox: `rankWitness_z2`]
>
> **(c)** No sentence Min(φ) of this kind is derivable from Z₂ together with all true Σ¹₁ sentences, and so all true sentences of arithmetic: whatever the numbering, and for every arithmetical φ whose relation contains the calls. [Lean, sandbox: `sigma_not_proves`]

**Which sentences are meant.** The conditions on Q and φ are about the natural numbers only. So (a) and (c) do not depend on how f or the calls are written down. The natural choices are these.
- Q₀(e, m, w): numbers up to w give a value and a witness for a finished computation of f(T, m) with this value, where e is the number of T in a fixed computable numbering. If e is not a number of a tape, or m = 0, the computation ends at once.
- φ₀(y, x): x is the number of a tape T, and y is the number of a tape called from T. This relation is recursively enumerable; φ₀ is any arithmetical formula that defines it in ℕ.

With these choices the first sentence is true exactly if f is total, and the second exactly if every tape has a rank [Lean: `exists_form`; Lean, sandbox: `calls_form`, `calls_true`]. As a corollary there is a sentence that is true if and only if f is total (every tape has a rank) and that is not derivable (`main`, `main_ranks`). That form alone says little: some sentence with the right truth value and without a derivation exists for trivial reasons (any false sentence in the one case, any true underivable one in the other). The content is in (a) and (c).

(a) and (c) are different in kind. "f is total" is a Π⁰₂ sentence; if it is true, it is itself a true sentence of arithmetic, so for f nothing like (c) is possible. And if f is total, then by (c) even Z₂ with the axiom "f is total" does not derive that every tape has a rank.

**Is f total?** The proof in the literature uses a large cardinal: Qi shows it under **I3**, the existence of a nontrivial elementary embedding V_λ → V_λ ([Q], Theorem 2.25 and Remark 2.26). In our library much less is enough: a cardinal κ with κ → (ω)^{<ω}, an ω-Erdős cardinal, gives a rank for every tape and with it that f is total [Lean]. We know of no proof without a large cardinal. None of (a), (b), (c) assumes that f is total, or any large cardinal. If the sentence in (a) or (c) were false, it would be underivable for the trivial reason that Z₂ with true axioms proves nothing false. With an ω-Erdős cardinal the sentences for Q₀ and φ₀ are true, and the statements say something about the strength of Z₂.

**Much of this rests on work of others**, above all of hzyhhzy and Goucher; section 9 says what is whose. In particular, (a) follows with moderate work from two texts of hzyhhzy.

## 2. Tapes, and one step

**Tape.** A list of n ≥ 2 rows. Row i is a strictly increasing tuple of natural numbers with at least three entries, the last two being i and i+1, together with a *step* ℓ, written after a slash.
- Rows 1 and 2 are (0,1,2)/1 and (0,1,2,3)/1. The tape with only these is the **zero tape** O.
- An odd number 2ℓ+1 of entries has step ℓ. Four entries have step 1. An even number 2k > 4 of entries has step k or k−1.

**Copying.** Let t be the last row, ℓ its step, n the number of rows. Let z be the entry number ℓ+1 of t counted from the right, and a the entry before it. The tape is *copyable* if n > 2, this a exists, a > 0, and the renaming below is defined.
- Take the rows a, a+1, …, z−1.
- Rename their entries x: if x is smaller than the first entry of t, it stays. If it is at least that but x < a, it must occur in t, and it becomes the entry ℓ places further right in t. If x ≥ a, it becomes x + n − a.
- Remove t and put the renamed rows, with their old steps, at the end.

**Completion.** Go through the rows of the new tape from the last to the first, and treat every row s (row i, step ℓ) with an odd number of entries greater than 3 as follows. Let u, v be its entries number ℓ and ℓ+1, counted from the left. Start with x = v, and replace x by the third entry from the right of row x, again and again, as long as the result is > u. Let T = {t₁ < … < t_k} be the numbers obtained in this way (v itself not included). If T is empty, nothing happens. Otherwise row i is replaced by k+1 rows. Number r = 1, …, k of them arises from s by putting t₁, …, t_r between u and v and replacing the last entry i+1 by i+1, …, i+r; its step is ℓ+r. The last one has all of T inserted and ends with i+1, …, i+k+1; its step is ℓ+k. In all later rows, entries > i are raised by k.

**M(p)** is the copied tape after completion.

**Types**, by the last row of a tape with more than two rows: *successor* if it is (0,1,2,n,n+1) (either step); *limit* if it is (0,1,2,a,n,n+1)/3.

**E(p, m)**, for the limit type with last row (0,1,2,a,n,n+1)/3: remove the last row; then m times: append (a, n′+1, n′+2)/1, where n′ is the present number of rows, and copy. Each round doubles the rows from row a on, so E(p, m) has 2^m of these blocks.

These are Definitions 2.6 to 2.22 of [Q]. A second program, written from the words above alone, agrees with our program for Qi's operations in 191,881 steps on random tapes, among them 5,253 in which completion adds rows [computation].

## 3. The function f and the rank

**f(p, m)**, for m > 0 ([Q], Definition 2.24). Use the first case that applies.

| Tape p | f(p, m) |
|---|---|
| zero tape | m·2^m |
| not copyable | f(p without its last row, m) |
| successor | apply x ↦ f(p without its last row, x) to m, 2^m times |
| limit | f(E(p, m), m) |
| any other | f(M(p), m) |

**The rank r(p)** ([Q], Definition 4.10) follows the same cases: 0; the rank of p without its last row; this rank plus 1; the supremum of r(E(p, m)) over m ≥ 1; r(M(p)). It is defined if the recursion ends, that is, if there is no infinite path of calls from p, where a limit tape may call E(p, m) for any m. If every tape has a rank, then f is total.

### Example 1: values by hand
f(O, 1) = 2, f(O, 2) = 8, f(O, 3) = 24. Write F₀(m) = m·2^m.

Let S = (0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2. The last row is of successor type; ℓ = 2, z = 2, a = 1, row 1 can be copied, so the third case applies. Hence f(S, m) is F₀ applied 2^m times to m:
- f(S, 1): 1 → 2 → 8. So f(S, 1) = 8.
- f(S, 2): 2 → 8 → 2048 → 2^2059 → 2^(2059 + 2^2059).

Call this function F₁. In the same way let F₂(m) be F₁ applied 2^m times to m.

### Example 2: copying and completion
- p = (0,1,2)/1 (0,1,2,3)/1 (0,3,4)/1 (3,4,5)/1. Here t = (3,4,5), ℓ = 1, z = 4, a = 3, n = 4. Row 3 is copied: 0 < 3 stays, 3 and 4 become 4 and 5. So M(p) = (0,1,2)/1 (0,1,2,3)/1 (0,3,4)/1 (0,4,5)/1. Its last row has a = 0, so it is removed, and so is the next one; f(p, m) = f(O, m).
- p = S (2,3,4,5)/1. Here ℓ = 1, z = 4, a = 3, n = 4. Row 3 = (0,1,2,3,4)/2 is copied: 0 and 1 stay, 2 is an entry of t and becomes the next entry 3, and 3, 4 become 4, 5. The new row 4 is (0,1,3,4,5)/2. Completion: u = 1, v = 3; the third entry from the right of row 3 is 2, that of row 2 is 1. So T = {2}, and M(p) = S (0,1,2,3,4,5)/3 (0,1,2,3,4,5,6)/3.

### Example 3: a limit row
L = (0,1,2)/1 (0,1,2,3)/1 | (0,3,4)/1 (0,1,2,4,5)/2 | (0,5,6)/1 (0,1,2,3,6,7)/3.

The last row points to row a = 3. E(L, 1): remove it, append (3,6,7)/1, copy rows 3, 4, 5, each entry ≥ 3 raised by 3:

O | (0,3,4)/1 (0,1,2,4,5)/2 | (0,5,6)/1 (0,6,7)/1 (0,1,2,7,8)/2 | (0,8,9)/1.

The last row is removed (a = 0). What remains has two successor rows, and otherwise rows (0,i,i+1)/1 that will be removed. So f(L, 1) = F₂(1) = F₁(F₁(1)) = F₁(8), which is F₀ applied 256 times to 8. In general E(L, m) has 2^m successor rows, so its rank is 2^m, and r(L) = ω.

All tapes and values in the examples are checked by program (`scratch/examples.py`).

## 4. Bashicu matrices

A matrix is a list of columns. In **parent form** each column is the list [p₀, p₁, …] of its *parents* in the rows 0, 1, …, given by column number, counted from 0; the list stops at the first row without a parent. An empty list is a zero column. All matrices here are *good*: parents lie to the left, and the parent in row r+1 is an ancestor in row r (reached by following parents in row r).

*From numbers.* For a matrix of numbers, the parent of column j in row 0 is the nearest column to the left with a smaller entry in row 0; in row r+1 it is the nearest ancestor in row r with a smaller entry in row r+1. So (0,0)(1,1)(2,0) is ∅, [0,0], [1].

**Expansion P[n].** If the last column is zero, P[n] is P without it. Otherwise let c be the last entry of the last column x, in row r. Remove column x and append n copies of the block c, …, x−1. In copy number i all parents ≥ c are raised by i(x−c); the first column of a copy takes the rows below r from the removed column (as it stands after i−1 shifts) and the other rows from column c.

*Examples.* (∅, [0])[n] is n+1 zero columns. (∅, [0,0])[1] = ∅, [0]; in numbers (0,0)(1,1) becomes (0,0)(1,0). (∅, [0,0], [1])[1] = ∅, [0,0], [0,0].

This is the usual version BM4 [Lean: `form_expand`]. The **standard** matrices are those reached by expansions from the seeds (0^N)(1^N), N = 1, 2, …. They are well-ordered by "reached by expansions" (R. Hunter). The order type of all of them is called |BM4| here, that of those with N rows |N|.

**Theorem (Goucher).** |BM4| is the proof-theoretic ordinal |Z₂|, defined as the supremum of the order types of arithmetical decidable linear orders on ℕ whose minimum principle is derivable in Z₂. [outside Lean, compiled by us]

## 5. Matrices into tapes

Let P be a good matrix with columns 0, …, h−1 and at most K rows, K ≥ 1. The tape **W′(P)** has the two rows of O and then for each column j a *band* of K+1 rows with the numbers D_j, D_j+1, …, D_j+K, where D_j = 3 + j(K+1):

| Row | Column j | Row of the tape |
|---|---|---|
| D_j | any | (0, D_j, D_j+1)/1 |
| D_j + 1 | zero | (0,1,2, D_j+1, D_j+2)/2, a successor row |
| D_j + 1 | parent c in matrix row 0 | (0,1,2, D_c, D_j+1, D_j+2)/3, a limit row |
| D_j + k, k ≥ 2 | parent c in matrix row k−1 | (D_c, …, D_c+k, D_j, …, D_j+k+1)/(k+1) |
| D_j + k, k ≥ 2 | no parent there | (0, D_j+k, D_j+k+1)/1 |

Example 3 is W′ of the matrix (0)(1), with K = 1: the bars separate the bands.

> **Lemma 1.** After deletions, the algorithm for f does the following on W′(P), P not empty.
> - Last column zero: the last row is of successor type, and without it the tape is that of P without its last column.
> - Last column [c] with one parent: limit type, and E(·, m) gives the tape of P[2^m − 1].
> - Last column with two or more parents: one step M gives the tape of P[1].
>
> (Equal up to rows (0,i,i+1)/1 at the end or between bands, which never matter.) [Lean: `sim`; also 27,055 random expansions by program]

*Proof.* Rows (0,i,i+1)/1 have a = 0 and are deleted. So the last row that counts belongs to the last parent c of the last column x, in matrix row k−1.

*k ≥ 2.* The row is (D_c, …, D_c+k, D_x, …, D_x+k+1)/(k+1). Here ℓ = k+1, z = D_x, a = D_c+k. The rows D_c+k, …, D_x−1 are copied: the upper part of the band of c, and the bands of c+1, …, x−1. Entries below D_c stay, D_c+i becomes D_x+i for i < k, and entries ≥ D_c+k are raised by D_x − D_c. This is what the expansion does with parents: a parent below c stays, a parent ≥ c is moved. The rows of column x below row k are still there, and the upper rows of column c are added to them; this is the first column of the copy. The renaming is defined, since all entries between D_c and D_c+k occur in the last row. Completion does nothing: in a completed row of the third kind one passes from D_j to the third entry from the right of row D_j = (0, D_j, D_j+1), which is 0; this is why the first row of a band has this form.

*k = 1.* The limit row points to D_c. After its removal row D_x stands at the end. One round appends (D_c, D_x+1, D_x+2)/1 and copies the rows D_c, …, D_x, that is, the whole bands of c, …, x−1, with one row (0,i,i+1) left over. Each of the m rounds copies all that is there from D_c on, so there are 2^m − 1 copies. ∎

*Example.* W′ of (0,0)(1,1), with K = 2, is O | (0,3,4)/1 (0,1,2,4,5)/2 (0,5,6)/1 | (0,6,7)/1 (0,1,2,3,7,8)/3 (3,4,5,6,7,8,9)/3. The last row copies only row 5 and M gives O | (0,3,4)/1 (0,1,2,4,5)/2 (0,5,6)/1 | (0,6,7)/1 (0,1,2,3,7,8)/3 (0,8,9)/1, the tape of (0,0)(1,0).

So on these tapes f and the rank are functions of the matrix. Write f(P, m) and r(P):

| P | f(P, m) | r(P) |
|---|---|---|
| empty | m·2^m | 0 |
| S·0 (last column zero) | x ↦ f(S, x), applied 2^m times to m | r(S) + 1 |
| last column with one parent | f(P[2^m − 1], m) | supremum of r(P[2^m − 1]), m ≥ 1 |
| last column with more parents | f(P[1], m) | r(P[1]) |

No good matrix has an infinite path of such calls (this uses the well-ordering of the standard matrices). So f has a value and r is defined on all tapes of this family, without any hypothesis. What is open is the totality of f on all tapes.

### Three tools
*Covers.* A cover of s by t is a strictly increasing map from the columns of s to those of t that takes the last column to the last one, and each parent in row r to an ancestor in row r.

> **Lemma 2.** (i) If S is a prefix of P and m ≤ m′, then f(S, m) ≤ f(P, m′); for a proper prefix r(S) < r(P). (ii) If s is covered by t and m ≤ m′, then f(s, m) ≤ f(t, m′) and r(s) ≤ r(t). [Lean: `Value.le_prefix`, `Value.le_cover`, `Rank.lt_prefix`, `Rank.cover`]

*Proof.* (i) Induction along the calls from P. The prefix without the last column is a prefix of every P[n] with n ≥ 1, so it is reached; and m < f(P, m). (ii) Induction along the calls from t. If the last column of s is zero, s without it is covered by a proper prefix of t. Otherwise the last column of t has at least as many parents as that of s. As long as it has more, or its last parent is not the image of the last parent c of s, replace t by the prefix of t[1] that ends with its first new column. This is still a cover, and values do not grow. It ends, since paths of calls are finite. Then the two last columns correspond, and s[n] is covered by a prefix of t[n]: copy i goes to copy i. ∎

*The matrix σ(s)*: put a new zero column in front of s and a new row at the bottom, in which the parent of each column is the column before it. (hzyhhzy.) Let **enc(s) = σ(s·0)·0**.

## 6. f bounds the length of paths

> **Lemma 3.** Let s be good and not empty, k ≥ 2, k′ > 0, and i + k′ ≤ 2^k. Then f(enc(s[i]), k′) < f(enc(s), k). [Lean: `enc_lt`]

*Proof.* The last column of enc(s) is zero. So f(enc(s), k) is the last member of g₀ = k, g₁ = f(σ(s·0), g₀), g₂ = f(σ(s·0), g₁), …, with 2^k ≥ 4 steps. Put M = g₁. Since f(p, k) ≥ k·2^k, we have M ≥ i + k′. The members increase strictly, so it is enough to show f(enc(s[i]), k′) ≤ g₂ = f(σ(s·0), M).

*s = S·0.* Then s[i] = S. The matrix enc(S) = σ(S·0)·0 is covered by σ(S·0·0) = σ(s·0), and k′ ≤ M. Lemma 2.

*The last column of s is not zero.* Let S be s without it and let T be the last column of σ(s); T has at least two parents. The last column of σ(s·0) has one parent, the column T. So the first call goes to the expansion with index 2^M − 1, and this is a **stack**: σ(S) followed by 2^M columns equal to T. On a matrix whose last column has two or more parents, f calls the expansion with index 1. For the last T on the stack this makes one copy of the block that s copies, and the other copies of T are carried along: up to columns that no parent chain of the rest uses, the result is the stack over S with one more copy of the block, now one T lower. After i such rounds one has a stack over s[i], with 2^M − i ≥ 2 columns T′ on it, where T′ is T with shifted parents. The parent of T′ in row 0 is the last column of σ(s[i]). Hence enc(s[i]) = σ(s[i])·[p]·0, with p the last column of σ(s[i]), is covered: the column [p] goes to the first T′, the zero column to the second. With k′ ≤ M, Lemma 2 gives the claim. ∎

**Blocks.** Give a matrix a clock, a number. A *block* is a path of one or more expansions of non-empty matrices, with indices at most J, while the clock goes from k to k′, where 4 ≤ k ≤ k′ and J + k′ ≤ 2^k. (hzyhhzy's definition.)

> **Lemma 4.** If L blocks one after the other lead away from (s, n), then L ≤ f(enc(s), n). [Lean: `walk_le`]

*Proof.* By Lemma 3 each block lowers the number f(enc(current matrix), current clock) by at least 1; for several expansions in one block, change the clock at the first. ∎

## 7. The unprovability of "f is total"

**The certificate.** Let C(a, b) be a bounded formula. The *search* for C from a visits the points (a+j)² + a, j = 0, 1, 2, …; there is an edge from point j to point j+1 as long as no c ≤ j satisfies C(a, c).

> **Theorem (hzyhhzy, on the basis of Goucher's compiler).** Suppose Z₂ proves ∀a∃b C(a, b). Then there is a fixed matrix s such that for every polynomial u with natural coefficients and all large n: every path of the search with L points, whose i-th point is at most u(n+i) for each i < L, is matched by L blocks from (s, n). [outside Lean, compiled by us]

*Idea.* Z₂ then also proves the minimum principle of the search: every non-empty set of numbers has a member from which no edge leads to a member. A proof of this is read as a program that asks for a member and, given one, for the next. Goucher's compiler runs this program on a machine whose state contains a Bashicu matrix, and every instruction expands the matrix. The path supplies the answers. As long as there are answers, the program must go on; so a path of L points gives L steps downwards from s. hzyhhzy's addition is the bookkeeping: the expansion indices stay so small that the steps are blocks in the sense above.

**The argument.** Suppose Z₂ proves ∀e ∀m ∃w Q(e, m, w), where Q is bounded and gives a value of f, as in section 1. Let C(a, b) say: for all e, m ≤ a there is w ≤ b with Q(e, m, w). Then Z₂ proves ∀a∃b C(a, b). Let s and N be as in the theorem, for u(z) = z² + z.

Let T be the tape W′(enc(s)) and e a number of it. Take n ≥ N, n ≥ e, n > 0, and let **v = f(T, n)**; this value exists by section 5. If C(n, c) holds, then c bounds f(T, n), since e, n ≤ n. So no c < v satisfies C(n, c), and the search from n has the points j = 0, …, v. These are v + 1 points, the i-th being (n+i)² + n ≤ u(n+i). The theorem gives v + 1 blocks from (s, n). By Lemma 4 there are at most f(enc(s), n) = f(T, n) = v. Contradiction. ∎

Put briefly: a proof in Z₂ that f is total would be controlled by one matrix s, and f, on the tape of enc(s), already outruns that matrix.

**True Π⁰₁ sentences.** A proof uses finitely many of them; together they are one sentence ∀z χ(z), χ bounded and true. If Z₂ + ∀z χ(z) proves ∀a∃b C(a, b), then Z₂ alone proves ∀a∃b (C(a, b) or some z ≤ b fails χ). For the natural numbers the added part is never true, so the new formula has the same true instances as C, and the argument above applies to it unchanged. ∎

In Lean this is `total_not_provable`, for every numbering of the tapes and every Q that gives a value of f. (Lean searches over pairs (e, m) directly, instead of the formula C used here.)

## 8. The size of the ranks

Let S_K be the matrix with the columns ∅, [0,…,0], [1,…,1], [2,…,2], each list of length K; in numbers (0^K)(1^K)(2^K)(3^K). Let **R_K = W′(S_K)**, with 2 + 4(K+1) = 4K+6 rows. The first one is

R₁ = (0,1,2)/1 (0,1,2,3)/1 | (0,3,4)/1 (0,1,2,4,5)/2 | (0,5,6)/1 (0,1,2,3,6,7)/3 | (0,7,8)/1 (0,1,2,5,8,9)/3 | (0,9,10)/1 (0,1,2,7,10,11)/3.

> **Theorem.** Every R_K, K ≥ 1, has a rank. For every N: |N| ≤ r(R_{N+2}) < |N+2|. So the supremum of the ranks is |BM4|. [Lean: `rankWitness_type`]

*Proof.* *Upper bound.* S_K is a standard matrix with K rows (it is the seed with K+1 rows, expanded with index 3). By the table in section 5 the rank of a matrix never exceeds its place in the order, that is, the order type of the matrices below it.

*Lower bound.* Put g(s) = r(σ(s·0)). As in Lemma 3 one shows g(s[n]) < g(s) for every n: σ(s·0) calls stacks of any height, from which s can be expanded with any index. So g goes strictly down along the whole order of the matrices, and g(s) is at least the place of s. Take the seed s with N+1 rows. Its expansions include all (0^N)(1^N)…(k^N), so all standard matrices with N rows lie below it, and its place is at least |N|. Finally σ(s·0), which is ∅, [0], [1, …, 1], [2], is covered by S_{N+2} (the identity map). With Lemma 2 (ii), |N| ≤ g(s) ≤ r(S_{N+2}). ∎

By Goucher's theorem |BM4| = |Z₂|; that his matrices, with their order, are ours is checked in Lean (`generated_iso`). This gives (b).

### The unprovability of "every tape has a rank"

*Step 1: derivations in Z₂.* Let φ be arithmetical, and let Z₂ derive Min(φ). Then there are a standard matrix s and a map F from the numbers to the standard matrices below s, such that φ(y, x) implies that F(y) is below F(x) (**Goucher**, outside Lean, compiled by us). So the relation of φ is well-founded, and all its ranks are at most the place of s in the order, which is less than |Z₂|.

*Step 2: true Σ¹₁ axioms (Kreisel's theorem, for Z₂).* **If Z₂ with all true Σ¹₁ sentences derives Min(φ), the ranks of φ are still bounded by an ordinal below |Z₂|.** [Lean, sandbox: `bounded_of_true_sigma`]

A derivation uses finitely many axioms; take one, θ = ∃X₁ … ∃X_k A. List the sets Xᵢ and the witnesses for the number quantifiers of A in one function, and let χ be the relation "p and q are finite pieces of such a function, neither contradicts A, and p has one more value than q and extends it". It is arithmetical.
- θ is true, so in ℕ there is an infinite path: a non-empty set B without minimal element for χ.
- Z₂ proves: if χ has a non-empty set without minimal element, then θ. For one can follow this set value by value, each time with the least value that still occurs; this gives a function defined everywhere, and so sets that satisfy A.

Let φ × χ be the relation on pairs that holds if both parts hold. Then Z₂ alone proves Min(φ × χ). Indeed, let P be a non-empty set of pairs. If Min(χ) holds, take a pair in P whose second part is minimal. If not, θ holds, hence Min(φ), and one takes a pair whose first part is minimal. By Step 1 the ranks of φ × χ are bounded below |Z₂|. Now rank_φ(x) ≤ rank_(φ×χ)(x, b) for every b in B, by induction: if φ(y, x), choose c in B with χ(c, b); then (y, c) is below (x, b). So the same bound holds for φ. Further axioms are treated one after the other. ∎

*Step 3: the tapes.* Suppose that the relation of φ contains the calls and that Min(φ) is derivable from Z₂ with true Σ¹₁ sentences. By Step 2 there is a bound o < |Z₂| for the ranks of φ. If a tape has a rank, this is at most the rank of each of its numbers in φ, since every call goes down in φ. By (b) some R_K has a rank greater than o. Contradiction. This is (c). ∎

The proof makes no use of f, and it compares tapes and matrices only outside the theory. The general form of Kreisel's theorem, |T + θ| = |T| for every Π¹₁-sound, recursively axiomatized T ⊇ ACA₀, is "a theorem that is commonly attributed to Kreisel" ([W], Theorem 1.2; for sets of such sentences Proposition 2.1; proofs are cited there from Pohlers and Rathjen). We proved the case of Z₂ ourselves and did not compare our proof with those.

## 9. Credits

| Part | Due to |
|---|---|
| Tapes, copying, completion, E, f, the rank; totality of f under I3; lower bounds for Laver tables by means of f | **R. Qi** [Q] |
| The first result of the kind of (a): f on explicit tapes dominates all functions provably total in Peano arithmetic (Theorem 3.23; it uses A. Weiermann's work on the Hardy functions) | **R. Qi** [Q] |
| Bashicu matrices; their well-ordering | **Bashicu (BashicuHyudora)**; **R. Hunter** [Hu] |
| The observation that tapes copy as matrices do | hzyhhzy credits **the googology community** [H, acknowledgements] |
| **First encoding** W(P) of a matrix as a tape, without successor and limit rows, and "one expansion P[1] = deletions and one M" (section 5, case k ≥ 2) | **hzyhhzy**, 13 October 2026 [H1] |
| **The idea of the second encoding**: successor and limit rows on the bands, so that E(m) expands with an index that depends on m | **hzyhhzy**, 15 October 2026 [H2], in an auxiliary calculus with other rows, without a statement on f or ranks. We found this text after W′ had been made |
| Covers, σ, the lemmas on copying for index 1, blocks; the comparison of expansions with parent form | **hzyhhzy** [H]. Our proofs are our own |
| The compiler from proofs in Z₂ to matrices; the calculus and its completeness; **\|BM4\| = \|Z₂\|** | **A. P. Goucher** [G]; his README names Hunter's proof and, for definitions and logic libraries, the project BMS-Well-Ordering-Lean |
| **The certificate** (section 7) and the form of the diagonal argument, there for Laver tables: Z₂ does not prove that the periods of the first rows are unbounded | **hzyhhzy** [H, `first-row-unprovability`], who states that GPT Astra obtained most of the results there |
| True Σ¹₁ sentences do not change the ordinal (section 8, Step 2) | attributed to **G. Kreisel**; [W]. The proof for Z₂ given here is our own |
| From a derivation of Min(φ) to a decreasing map into the matrices (section 8, Step 1) | **A. P. Goucher** [G] |
| The classical source of section 7: from a proof of a sentence ∀a∃b C(a, b) one reads off a bound by a recursion along the ordinal of the theory; so a function that outruns all of these is not provably total | **G. Kreisel** 1951, 1952 [K] for arithmetic; general form in H. Friedman and M. Sheard 1995 [FS]. That true Π⁰₁ axioms do not matter for this is also ascribed to Kreisel [memory] |

**What follows from hzyhhzy's texts with moderate work.** Statement (a): take the first encoding [H1] and the certificate [H, `first-row-unprovability/proof.md`, section 3]. Our first proof was this combination. We did not find (a) stated anywhere. From (a) it also follows that Z₂ alone does not prove "every tape has a rank", since ranks for all tapes make f total; so this weak form follows from the same texts.

**What we have not found elsewhere:** the size of the ranks (b); the form (c) with true Σ¹₁ sentences, which follows from (b), Goucher's theorem and Kreisel's; the encoding W′ inside Qi's own rules; the proof that f itself counts the blocks (Lemmas 3 and 4), which replaces a count by three-column matrices in [H]; the check in Lean. "Not found" means a search on 25 December 2026 in the places we could reach.

**The strength was expected.** hzyhhzy's README conjectures "that completion can make BLP grow far faster than BMS". In a text on the background, Qi reports the conjecture that the limit of the Bashicu matrices is of the size of the ordinal of Z₂, and that this "suggests the possibility of independence phenomena far beyond PA. This remains speculative: the relevant identification and independence statements have not been proved" [Q2, on his system IBLP]. The identification is now Goucher's theorem. Qi also states ranks of single tapes, ε₀ and ψ(Ω_ω), as calculated, with proofs announced.

## 10. What is checked where

"Library": Lean in our repository, no hypotheses. "Sandbox": our Lean, which needs modules of others. "Outside": Lean of others, compiled by us, proofs not read. All with the axioms `propext`, `Classical.choice`, `Quot.sound`.

| Step | For | State | Lean name | Whose |
|---|---|---|---|---|
| The calls on the tape of a matrix are expansions (Lemma 1) | all | library | `sim` | encoding: first form and idea hzyhhzy, second form changed here; proof ours |
| Parent form = matrices of numbers = Hunter's standard matrices | all | library | `standard_iff`, `hun_iff` | definitions: BM4, Hunter |
| R_K has a rank; the supremum is \|BM4\| (section 8) | (b), (c) | library | `rankWitness_type` | ours |
| Goucher's matrices, with their order, are these | (b), (c) | sandbox | `generated_iso` | ours |
| \|BM4\| = \|Z₂\| | (b), (c) | outside | `z2_eq_bm4` | Goucher; well-ordering after Hunter; definitions and logic library from BMS-Well-Ordering-Lean (EgoFakeFantasy) and YesMetaZFC (lanxinge) |
| **(b)** | (b) | sandbox | `rankWitness_z2` | together |
| A derivation of Min(φ) gives a decreasing map into the matrices below one matrix | (c) | outside | `rankClosed` | Goucher |
| So the ranks of φ are bounded below \|Z₂\| | (c) | sandbox | `bounded_of_derivation` | ours, a corollary |
| Kreisel's theorem for Z₂: true Σ¹₁ axioms do not change this | (c) | sandbox | `bounded_of_entails`, `hasPath_sigma`, `bounded_of_true_sigma` | theorem: attributed to Kreisel; this proof ours |
| "Every tape has a rank" as a sentence | (c) | sandbox | `calls_form`, `calls_true` | ours |
| **(c)** | (c) | sandbox | `sigma_not_proves`; corollary `main_ranks` | together |
| f on tapes = f on matrices; Lemmas 2, 3, 4 | (a) | library | `value_matrix`, `Value.le_cover`, `enc_lt`, `walk_le` | ours; that a matrix controls a proof in Z₂ is hzyhhzy's idea |
| Diagonal argument | (a) | library | `no_certificate_pair` | ours; the form of the argument hzyhhzy's |
| "f is total" as a sentence | (a) | library | `exists_form` | ours |
| Certificate | (a) | outside | `minimumProof`, `certificate_of_proof` | hzyhhzy, on Goucher's compiler |
| True Π⁰₁ axioms; **(a)** | (a) | sandbox | `total_not_provable`; corollary `main` | together |
| Calculus, soundness, completeness | (a), (c) | outside | `HilbertDerivation`, `NativeCompleteness.derive` | Goucher; logic library from YesMetaZFC |

The files for (a), (b) and (c), with everything they import, mathlib included, were replayed by the kernel from nothing. Three of Goucher's files needed small changes in proofs for our version of Lean; statements and definitions are unchanged.

**What a person has to read or to accept.**
- That the formal definitions mean what is said here: `Z2`, `HilbertDerivation`, the minimum principle `sentence`, `Sigma11`, `total`, `TrueZ2`, `Valid`, `HasRankRaw`, `Computes`.
- Σ¹₁ sentences are taken in the form ∃X₁ … ∃X_k A, with no quantifiers over sets and no equations between sets in A; Π⁰₁ sentences in the form ∀z χ(z), χ bounded. That every such sentence can be brought to this form in Z₂ is standard.
- Goucher's |Z₂| is a supremum over arithmetical decidable linear orders. By `bounded_of_true_sigma` no arithmetical relation at all gives more. That the narrower classes of orders in use give as much is [literature].

## 11. What is not shown

- Not that f is total, nor that every tape has a rank.
- Nothing beyond Z₂: for third-order arithmetic, Zermelo set theory and ZFC the questions for f and for ranks are open as far as we know. hzyhhzy has such results for the periods of Laver tables; that f is total is not known to imply that these are unbounded.
- Nothing on a single tape. (b) speaks of a sequence of tapes. Is there one tape whose rank is at least |Z₂|? For such a tape p, "the calls from p are well-founded" would not be derivable from Z₂ with all true Σ¹₁ sentences [Lean, sandbox: `one_tape`]. We know of no such tape.
- The method uses only tapes of the form W′(P). On them completion never adds a row, so nothing here measures what completion can do.

## References

- [Q] R. Qi, *Notes on Laver tables*, arXiv:2501.06733v5.
- [Q2] R. Qi, `laver-tables-background.md`, repository QiRenrui/basic-laver-pattern, commit 98868a6.
- [H] hzyhhzy, repository laver-table-results, commit `e293216d0d51591e1c216c9f0b91136f2c52d212`. [H1] there, `iblp/proofs/output/iblp-laver-bms-20261013/balanced-ribbon-bridge.md`. [H2] there, `iblp/proofs/scratch/iblp030-8h-20261015/lift-participating-bms-spare.en.md`.
- [G] A. P. Goucher, repository z2_eq_bm4, commit `9bd7bb00bf9f6f191be45704c38b9f019278765c`; the compiler as used by [H] and by us: commit `fd800eccc0d345f9d23dddbe86781d92c0de86b0`.
- [Hu] R. Hunter, arXiv:2307.04606.
- [W] J. Walsh, *Characterizations of ordinal analysis*, arXiv:2209.09765v2. Proofs of Kreisel's theorem are cited there from W. Pohlers, *Proof Theory: The First Step into Impredicativity*, Springer 2008, Theorem 6.7.5, and M. Rathjen, *The realm of ordinal analysis*, 1999, Proposition 2.24.
- [K] G. Kreisel, *On the interpretation of non-finitist proofs* I, II, J. Symbolic Logic 16 (1951) 241–267, 17 (1952) 43–58. Not read; the attribution for Peano arithmetic follows the Stanford Encyclopedia of Philosophy, "Proof Theory", appendix F.
- [FS] H. Friedman, M. Sheard, *Elementary descent recursion and proof theory*, Ann. Pure Appl. Logic 71 (1995) 1–45. Not read; named in the same appendix.
