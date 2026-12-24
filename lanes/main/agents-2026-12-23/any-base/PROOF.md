# The finite theorem for every base step

24 December 2026 · Claude (Opus 5.6), subagent · Grade of this text: **[hand]**; section 6 says what is also in Lean. Definitions and numbers such as 5.3 or U.5 are those of `../finite-paper/PROOF.md` and `../unique-reading/PROOF.md`. No ranks of tapes, no statement about strength.

## 1. What a base step is, and the theorem

There the two rows T₀(j) = (3,4,j,j+1;1), node(j,j+1) are fixed; this is the base ε. Now let **T** be any function that gives for each number j a tape T(j). Read 5.2 to 5.5 with T₀(j) = T(j), and T_{k+1} from T_k as in 5.2. This gives R_k, print, parse, the canonical codes and ≺ **over T**. One change in the parser: parse(Stem ++ P) = D(|P|, 0, P), with |P| in place of |P| ∸ 20, because |T₀| need not be 2. In RCA₀ the function T is a set; "p.r." then means "p.r. in T", and all functions and tests are still given by Δ⁰₁-comprehension.

fe(r) is the first entry of a row r, e₄(r) the fourth, 0 if there is none. Conditions:

 **(S1)** |T(j)| ≥ 1 is the same number for all j ≥ 5.
 **(S2)** For all j ≥ 5 the first row of T(j) has fe = 3.

The library's condition `Segment T` says: T(j) begins with (3,4,j,j+1;1), and T(j+d) is T(j) with each entry ≥ c raised by d, for 5 ≤ c ≤ j. It implies (S1) and (S2). `Jumps T F` is `Segment T` and a statement on ranks, which is not used here.

**Theorem.** RCA₀ proves, for each T:
 (a) The canonical codes over T with ≺ are a strict linear order; with KT(Σ) they are a well-order. *No condition on T.*
 (b) Let T satisfy (S1), (S2). For each legal source p, print(p) over T is a canonical code over T, and parse returns a source with the value of p. So the canonical codes over T are exactly the tapes print(p), and for legal p, q: print(p) = print(q) iff p⟨0⟩ ≡ q⟨0⟩, and print(p) ≺ print(q) iff p⟨0⟩ < q⟨0⟩.
 (c) Let T and T′ both satisfy (S1), (S2). Reading over T and printing over T′ is an isomorphism from the canonical codes over T to those over T′. In particular all these orders are isomorphic to the one over ε.

**What this answers.** The order does not see T: it is the order of values, and values are computed from sources. For (a) one needs almost nothing, see section 2. The step matters only for (b): that each source has its tape among the codes. There unique reading is needed over T; it does not follow from unique reading over ε by a map of rows that I could find, because such a map must know where the copies of T begin, and that is the reading itself. But the proof over ε mentions the two rows T₀ in four places only (section 3).

## 2. Proof of (a)

Two facts are used, and neither mentions T.
 1. *The parser returns legal sources* (13.1): `pack` makes a legal move from legal pieces, for any rows.
 2. *print(p) depends only on canon(p).*
≺ is the order of the values of the sources src(U) (12.1 to 12.3), so it is irreflexive and transitive. If U, V are codes and neither U ≺ V nor V ≺ U, then the values of src(U), src(V) are ≡, so canon(src U) = canon(src V), and U = print(src U) = print(src V) = V. With KT(Σ) no sequence of values of sources descends (section 11 there, which is about sources only). ∎

*Totality of the functions.* The recursion for D goes down in m; the stream goes down in |V|, since a kid uses at least |L| ≥ 4 rows, for every T.

## 3. Where the step occurs in the proof of Theorems U and A

| place | used of T₀ | now |
|---|---|---|
| U.1 (b), U.3, U.5, "closed" | row 0 of T_l(j) has fe = 3 | (S2); T_l(j) begins with T(j) |
| U.1 (d), U.3 | the row number \|T_a\|+4 of T_l(j), a < l, has fe = 3; \|T_l(j)\| does not depend on j | (S1); T_{a+1} is T_a, four rows of Bl, then (3,4,…), node; so \|T_l\| = \|T\| + 6l |
| A.2 | a move has at least \|T_k\| + 19 rows; \|T_{k+1}\| ≥ \|T_k\| + 1 | the same count: 5 + \|T_k\| + 4 + 5 + 5 |
| **U.2** | no row of T₀(j) has fe = 0 and e₄ = 3 | **false for some T;** section 4 |

The maps up and rel are injective and act on fe and e₄ as in U.1 (c), for all rows. U.4, U.6, U.7, A.1 and the proof of Theorem U use T only through these places. If T satisfies also

 **(S3)** no row of T(j), j ≥ 5, has fe = 0 and e₄ = 3,

then U.2 holds with the same proof, and Theorems U and A hold as they stand. This is the case that is in Lean.

## 4. Without (S3)

U.2 is used once, in U.5, to exclude that a kid A is a proper beginning of a kid A′, and the next row of A′ looks like a link. Call the row number n ≥ 1 of a tape *bad* if it has fe = 0 and e₄ = 3.

**B.1** *Let A′ = R_k(p′), p′ legal, and let its row n be bad. Then there are l and a legal p″ such that, with s = |R_l(p″)|: R_l(p″) = A′↾s, s < n < s + |T|, and row s of A′ has fe = 3.*
*Proof.* Induction on p′, for all k. The seed has no bad row. raise: clear. p′ = move a b K w, by the place of the row n:
 - in R_k(a): the hypothesis for a.
 - in T_k(slot R_k(a)): only the first |T| rows can be bad; the others are rows (3,4,…) and node(j,·) with j > 3. Take p″ = a, l = k. The row number 0 of T(j) has fe = 3 by (S2), so n ≠ s.
 - in the four rows of Bl: these are (3,4,…) and node(j,·); not bad. In a copy rel(·): e₄ ≠ 3 by U.1 (c).
 - in the block of w[r]: a link node(o+·,·) is not bad. For a kid, up^o_W keeps 0 and 3 and gives them to no other number, so again only the first |T| rows of up^o_W T_k(o) can be bad, and not the first of all. Take l = k and p″ = move a b K (w↾r). It is legal, and its rows are the rows of A′ before this block, as each block depends only on the blocks before it. ∎

**B.2** *Let N be a number such that U.5 holds whenever the common tape V ++ X has fewer than N rows. Then*
 (i) *U.6 holds for all tapes U with at most N rows;*
 (ii) *if A = R_c(a) and A′ = R_{c′}(a′), a and a′ legal, A = A′↾|A|, |A| < |A′| and |A| ≤ N, then the row number |A| of A′ is not bad.*
*Proof.* (i) The proof of U.6 applies U.5 to the blocks of two sections with one base; the common tape is a part of U without this base.
 (ii) Suppose it is bad. Take l, p″, s from B.1 for n = |A|, and P″ = R_l(p″). So P″ = A↾s, |A| < s + |T|, and row s of A has fe = 3. Since |A| > s ≥ 5, A is not the seed: leaving out raises, A = R_c(move a₀ b K w) with a new c; let A₀ = R_c(a₀). As |A| ≥ |A₀| + |T|, we have |A₀| < s. So P″ is not the seed either, P″ = R_{l′}(move p₀ b′ K′ w′), P₀ = R_{l′}(p₀). In the tape A, both A and P″ are sections: after P″ comes a row with fe = 3. (c,A₀) and (l′,P₀) are beginnings in A.
 If |A₀| < |P₀|: |A₀| < |P₀| < |A|, against (i) for the section A. If |P₀| < |A₀|: |P₀| < |A₀| < |P″|, against (i) for the section P″. If |A₀| = |P₀|, then A₀ = P₀, c = l′ by U.3 (i), the second pieces are equal by U.4, and U.5 applies to the blocks of A and P″, on a common tape with fewer than N rows. Because s < |A|, |w′| < |w|, and the block number |w′| of A begins at row s. This row has fe = 3, so the block is a kid. It has more than |T| rows, so |A| > s + |T|. Contradiction. ∎

**B.3** *U.5 holds for every T with (S1), (S2).*
*Proof.* Strong induction on the number N of rows of V ++ X, for all data of U.5; the statement is a test after universal quantifiers. In the proof of U.5 only the case of two kids with |A| < |A′| has to be changed. There the row number |A| of A′ is bad, as shown there. Also A = A′↾|A|, since up^o_W rel is injective, and |A| < |A′| < N. By the induction hypothesis U.5 holds on common tapes with fewer than N rows, so B.2 (ii) applies: the row is not bad. ∎

With B.3 in place of U.2 and U.5 the proofs of U.6, U.7, Theorem U, A.1, A.2 and Theorem A are those of `../unique-reading/PROOF.md`.

## 5. Proof of (b) and (c)

(b) The corollary there: canon(p) is legal (values and canonical sources do not mention T), so Theorem A and U give r = parse(print p) with r⟨0⟩ = canon(p)⟨0⟩, hence canon(r) = canon(p) and print(r) = print(p). If print(p) = print(q), Theorem U gives canon(p)⟨0⟩ = canon(q)⟨0⟩, so p⟨0⟩ ≡ q⟨0⟩; the other direction is fact 2 of section 2. The last claim holds because src(print p) has the value of p up to ≡.
(c) U ↦ print over T′ of src(U). By (b), over T and over T′, it keeps and reflects ≺ and equality. It is onto: print(p) over T′ is the image of print(p) over T. ∎

## 6. What is in Lean

*Added later on 24 December:* section 4 and the link to `Segment` are now in Lean as well, and the canonical tapes over T are a set of the model there; `../any-base-2/NOTE.md`. What follows describes the modules `RoadWeakBaseBas*`.

Modules `LogicUnity/CrossRepo/RoadWeakBaseBas{Row,Read,Ord}`, namespace `WeakBase.Bas`, for every model of RCA₀. A step is a structure `Stp`: a function T of the model with (S1) and (S2) for all j, and (S3) for j ≥ 4.

| here | Lean |
|---|---|
| (a), for any print and reader with facts 1 and 2 | `order_any` |
| Theorem U over T, with (S3) | `unique_reading` |
| (b): equal tapes iff ≡ values; the order | `prt_iff`, `tLt_prt` |
| the tapes print(p) are linearly ordered; with KT(Σ) no sequence descends | `tp_lin`, `tp_wo` |
| (c) as a statement on sources; from ε to T as a function | `change`, `carry` |
| over ε these are the old definitions | `prt_eps`, `tp_eps` |

**Not in Lean:** the parser over T and Theorem A over T; section 4 (steps with a row that violates (S3)); that `Segment` gives `Stp` when a tape of the library is coded in ℕ. Without the parser the canonical tapes over T are given by "there is a source p"; so in Lean they are a class, and "well-order" is said by "linear, and no sequence of the model descends".

## 7. The families in the library

All families in the library that are proved to be `Segment` satisfy (S1) and (S2), by the definition of `Segment`. (S3) also holds for the following; the reason is that each of them adds only rows (3,4,…), rows node(a,·) with a ≥ j, or copies rel(V), in which e₄ ≠ 3.

| family | `Segment` in | also `Jumps` (base steps in the full sense) |
|---|---|---|
| `epsStep` (base ε) | `epsilon_jump` | yes |
| `upgrade T` = `capStep (feed T)` | `Jumps.derivative` | yes, if T is |
| `omegaRows T` | `Jumps.omega` | yes, if T is |
| `largeRows T` (the step under one raise, T₁) | `Jumps.large` | yes, if T is |
| `attach A T`, A a position, for example `atBlock V` | `Position.atOne` | yes, if T is |
| `capStep T`, `feed T`, `grow r T`, `embedAt r V T`, `placed T V`, `movePosition T`, `higher V T`, `withReader A T` | `Segment.cap`, `.feed`, … | not claimed there as `Jumps` |
| `two S S′`, `many S m`, `innStep`, `ptrStep` | `segment_two`, `segment_many`, `segment_inn`, `segment_ptr` | not looked up |
| `feedTwo` | `feedTwo_segment` | not looked up |

In Lean, inside a model: `Stp.of B` (any rows B at the place 5 with the conditions), `Stp.cap`, `Stp.feed`, `Stp.add`, `Stp.up k` (the step T_k), `eps`.

A `Segment` with a row that violates (S3) exists, for example T(j) = (3,4,j,j+1;1), (0,1,2,3,j+1,j+2;3). I do not know whether such a step can satisfy `Jumps`; by section 4 it does not matter.

## 8. Computation

`scratch/anyb.py` runs the tests of unique reading (13,535 sources at levels 0 and 1, tapes up to 900 rows; for short tapes all readings are listed) for other steps. Results: `NOTE.md`.
