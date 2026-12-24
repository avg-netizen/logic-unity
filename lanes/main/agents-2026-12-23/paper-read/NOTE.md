# paper-read: the paper proof for components 5, 8 and 10, read as section 18 of it asks

24 December 2026, Claude (Opus 5.6), subagent. Read: `../finite-paper/PROOF.md`, all of it (commit 2b61872); repairs in commit ffc7762.

**This does not replace the independent reader of decision 9.** I am a session of the same model as the author, I have worked on this project's Lean modules on RCA₀ for many tasks, and I cannot exclude that I saw parts of the older proof texts before. For this verdict I used the text alone: no Lean file, no older proof, no scratch file of the author. The aim is that an outside reader finds no gap.

**Verdict: complete after the listed repairs.** No false step. All repairs are small and in the text now. After the reading no step was in doubt, so I compared nothing with Lean.

## Repairs made in the text

| Place | What was missing | Now |
|---|---|---|
| 1.3 | the induction formula for "two tables agree": "induction on \|y\|" without saying over which y | written out, with the reason why it is a test |
| 6, table | no row for "normal form", "object of a given kind", "sorted"; A_X was listed with calls to its parts only, but A_X(s^t) also calls A_[](t); f·k (12.6) missing | rows added |
| 7.2 | "normal forms are closed under + and ⊙" had no proof | two lines |
| 8.2 | a chain "⇒ … = … ⇒ …" that read as if s₁ ≠ > were needed for the second half; 8.3 and 8.5 use the second half alone | two statements |
| 8.5, case 3 | why p ≡ p″ gives p ≡ p′ ≡ p″ | the hypothesis for (p′, p″, p) |
| 9.2 | why x⊕y is sorted | one line |
| 9.5 | the case x′ = [] of the second induction | added |
| 9.6 | the cases y = [], z = [] | added |
| 12.2 | "part" means in 8.2 only p, q and the first atom; here all atoms are meant | *reduced* defined by recursion |

## Verdict for each arrow of decision 9

| Arrow | Sections | Verdict | How rebuilt; what a reader must supply |
|---|---|---|---|
| Totality of the comparator | 1.3, 2.3, 6 | right | calls in the clauses: (p,p′), (q,q′), (c,c′); in s_i(u;v) the pairs (p,v), (q,v), (a,v); in s_i(v;u) the pairs (p′,u), (q′,u), (a′,u). All in the table, each with a smaller sum of codes |
| Totality of the parser | 5.4, 6.2, 6.3 | right | tapes on which D is called: P (with k+1), P↾i, Y′. Y is a final part of P cut at its end; unr and dn lower entries or keep them; so Y′ ≤ P. m goes down in each call. Stream: a link uses 1 row, a kid λ+n ≥ 1 rows and at most \|V\| |
| Legality | 13.1 | right | induction on m, for all k, P; inside it on V, for all xs. Event number i is a kid or a link < \|xs\|+i; with xs = [] the letter d+l has l < i |
| L1 (the comparator is a total preorder) | 8.1 to 8.6 | right, two gaps closed (8.2, 8.5) | table below |
| L2 (canon keeps the value) | 14.1, from 12.1 and 13.3 | right | for legal p only. The theorem uses 13.3 instead |
| Notations | 7 | right, one gap closed (7.2) | normal form is used in a+0 = a, in (z), and in the last law of 7.3 |
| Sums, trees | 9, 10 | right, three gaps closed | table below |
| Part (b) | 11 | right | of canon, print and the parser only: they are p.r. |
| Normal-form identities | 12 | right, one definition made exact (12.2) | 12.6 (2): for p = d the letter moves from "≥ d" to "< d+1", and f(d) = j < j+1. 12.7 is used in 12.11 with i := d and x = say i, in 12.10 (2) with i = 3 and x = say 0. 12.12 uses that every term of s has an atom (12.4) |
| Linearity | 13.2 to 13.4 | right | tidy keeps "sorted" by 12.1; equal canonical sources give equal tapes |
| Induction formulas | list in 18 | right | every induction in the text is in the list, and none is in it that is not there. With the quantified variables removed, each formula is a test, with parameters X, E, f, (U_n) |
| Sequence comprehension | 6.4, 11 | right | formed are the code set, the order, and (p_n), (t_n); each is p.r. in the given sequence. KT(Σ) is used once |
| Definitions | 2 to 5 | unambiguous | programmed from the text alone, see below |

**8.3, the pairs to which the hypothesis is applied** (all have a smaller sum than (u,v)):

| Case | y | Pairs |
|---|---|---|
| (D1) not p < v | p, (β) | (v,p); (u,z), z a part of v |
| (D1) q > v; q ≡ v, c ≠ [] | q, (α); q, (β) | (v,q); (u,z) |
| (D1) a > v; a ≡ v, c ≠ [(a,0)] | a, (α); a, (β) | (v,a); (u,z) |
| (D2) q ≡ v, c = []; a ≡ v, c = [(a,0)] | q; a | (v,q) or (v,a); (u,z) |
| Conclusion, n = n′ | | p < p′ and p ≡ p′: (v,p); q < q′ and q ≡ q′: also (v,q); then (v,a) |

**10.7, symbol by symbol:**

| Symbol of y | Same symbol in x | x ⊴ component 1, 2, 3 |
|---|---|---|
| b₀ | 9.5, second sum sorted (V4) | 9.3; 9.4 (V4); a₀, value [] |
| b₁ | 9.7, exponents by 10.6 | 9.7; 9.9 with (V1), (V3); a₀ |
| b₂ | 8.6 with (V2) | 8.4: p < u; q ≤ u; c ≤ [(u,0)] |
| b₃ | hypothesis at n+1 | a₀; a₀; 10.5 for y₃ |

## Computation

`scratch/defs.py` programs sections 2 to 5, 10.1 and 12 from the text. `scratch/run.py`, log `run.log`: all values of section 5.6 agree, the 16 rows included; the lemmas of sections 7 to 13 on random and small objects, no exception. The parser: 281 canonical codes with at most 260 rows, made from random legal sources; in all of them the parser finds a legal source that prints the same tape, and no two of them are ≡. Of 843 changed tapes (one entry raised, a row left out, or cut) the parser accepts 17, each with a legal source; the others are undefined. `scratch/ctl.py`, log `ctl.log`: 12.11 in 19723 cases, 10.6 and 10.7 on trees built for the purpose; and false variants (hypotheses "sorted", "reduced", q ≤ q′ left out, and others) are refuted by the same kind of test. This finds slips; it proves nothing, and it says nothing about nonstandard numbers.

## Larger changes, proposed only

1. **Move section 16 (Lean names) to a file of its own.** Section 18 asks the reader not to use it; a reader who has it before the eyes cannot forget it. For the same reason point 5 of "What is claimed" could go without "also in Lean".
2. **A page before section 5** in words: which rows of a block belong to p, to q and to the kids, why the numbers δ and (o∸4)+λ occur, and one run of the parser on print(M([s];[0])). The definitions are unambiguous without it, but the reader has to find the picture alone.
3. **Section 15, point 1** is the real limit: nothing in the proof tests that the definitions are the intended ones. The text could name the place where they are compared with the source, and give the reader a program after he has written his own; `scratch/defs.py` can serve.

## Rows of BLOCKED-OPUS56.md

The text touches none of them; nothing was left out.
