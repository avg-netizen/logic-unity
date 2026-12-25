# First-row periods of non-dyadic Laver algebras (target `laver-periods`)

25 December 2026. Source: J. P. Aguilera, M. Iannella, *Non-dyadic Laver algebras*, arXiv 2610.06106. The only version is v1 (5 October 2026); read in its TeX
source. The text that could go to the authors is `TEXT.md`; nothing has been sent.

## 1. What fails and what is open

- **The limit is not proved false.** No infinite family of sizes with bounded period is proved. The computation speaks strongly against the limit.
- **lim sup = ∞ is not proved** in PA or ZFC. It follows from "A_∞ is free", hence from I3.
- No error was found in the argument of the literature note for the printed form. Its remark on period 2, "the last at 1491, 1495, 1499", only
  reflects that the computation stopped at 1500: up to 131,072 there are 24,402 such sizes, the last 131,070.
- No Lean: no short closed statement came out.

## 2. What the paper says

- Definition (introduction): S_N on {1, …, N}, a⋆1 = a+1 for a < N, N⋆1 = 1, and "for all a ≤ N, b < N, a⋆(b⋆1) = (a⋆b)⋆(a⋆1)".
- Period (section 4): "the period of a … in S_N, denoted by τ^N(a), is the least integer p ≤ N such that a⋆p = N".
- **Conjecture 1:** "It is provable in Peano Arithmetic that lim_{n→∞}(τⁿ(1)) = ∞." So "lim" is what is printed in the newest version.
- **Conjecture 2:** "For every a ≥ 2, there is n such that τⁿ(1) = a. Indeed, there are infinitely many such n."
- Proved there: projections S_{N'} → S_N exist iff N divides N' and N is a power of 2 (Theorem 3.2); a criterion for corner embeddings (4.2); 2^ℵ₀ direct limits. On
  periods nothing is proved; section 5 has plots up to about 125,000.
- For N = 2^m this is the classical Laver table (their Proposition 2.3, after Dehornoy), so the same first-row period. The paper itself says that the statement for 2^m is not
  provable in primitive recursive arithmetic and quotes Qi for PA. **So Conjecture 1 as printed conflicts with what the paper quotes a page earlier.** A misprint for
  lim sup is likely.

## 3. The printed form: PA does not prove it

| Step | Status |
|---|---|
| PA: limit ⟹ U ("the periods for 2^m are unbounded") | by hand, immediate |
| PA ⊢ U ⟹ F (critical sequence) is provably total, by F(n+1) = G(F(n)+1) − 1 | by hand, from Dougherty–Jech Lemma 4.3 |
| I3 ⟹ F dominates every provably total function of PA | published: Qi, arXiv 2501.06733v5, Theorem 1.1 |
| U alone ⟹ the same (LU-A-T3) | by hand, on Qi's proof |
| hence PA, and PA + all true Π⁰₁ sentences, do not prove the limit | by hand |

**With published results only:** if ZFC + I3 is consistent, PA does not prove the limit. This needs neither LU-A-T3 nor any lemma of ours beyond the first two rows.

**Check of LU-A-T3** (note A-R04). The project's copy of Qi's source is identical to v5 (3 July 2026). Sections 2 and 3 read once. Result: it holds, in the sense "resting on Qi's proof as written".
- The two replacements are correct. LIN gives exactly Qi's Lemma 2.5: his "m-lined" is the hypothesis of LIN. FLS gives exactly the well-foundedness that his
  Definition 2.28 needs; the intermediate embedding of his Lemma 2.19 also has its critical point below the last cardinal, as FLS requires.
- Other uses of embeddings (2.1, 2.3, 2.4, 2.8, 2.11, copying, completion, E) are consequences of the algebra laws. Composition occurs only in Lemma 3.6 (jⁿ) and can be
  replaced by repeated application.
- **Corrected 25 December after an independent reading (`../laver-read/NOTE.md`):** the transfer sentence is confirmed as a remark and no longer needed: Lemma C of the text proves Lemma 3.1 from tables up to A₁₃, with κ₃¹⁰ < κ₅ and so F(n+4) in the bound. The remark on Theorem 3.23 in the next item is wrong in part: reading "≥" does not repair it, Lemma 3.20 and Proposition 3.21 do.
- Lemma 3.1 (j₍₁₁₎) and κ₃¹⁰ < κ₄ come from Dougherty. That they transfer is a sentence in Dougherty–Jech, section 9, not a proof that we checked.
- Slips in Qi that do no harm: Lemma 3.6 prints step 2 for an embedding of step 1; in Proposition 3.21 (successor and limit step) and at the end of Theorem 3.23 the equality with a Hardy
  value should be "≥". The inequality holds because λ[n+1] descends to λ[n]+1 at arguments ≥ 1.
- The ordinal bookkeeping (Lemmas 3.9, 3.13, 3.15, 3.22) was read, not derived again.

**Soundness of PA** is used once: from "PA ⊢ U" to "U". Only soundness for Π⁰₂ sentences is needed. It could be replaced by the consistency of PA if PA proved "U implies Σ₁-reflection for PA".
That means formalizing LU-A-T3 in PA, which is not done.

## 4. An outside result in Lean, checked in the lane `outside-z2`

github.com/hzyhhzy/laver-table-results, folder `zermelo` (December 2026; by its README mostly obtained by an AI system; no licence for the whole). Claim: Zermelo set theory with foundation and full
separation, plus all true Π⁰₁ sentences, does not prove U (`Zerm.Z_truePiOne_not_proves`). The lane `outside-z2` (its NOTE, section 5a, commit c632b05, 24 December) has built the
Lean files in isolation, with a kernel replay, standard axioms only, and has read the definitions; its judgement is "holds as said". I read `README.md`, `proof.md` and two Lean files as text and ran nothing.

- *Convention:* the same as Aguilera and Iannella for n = 2^m. Their tables live on the residues modulo 2^m, with 0 in the place of 2^m, defined by a⋆1 = a+1 and left distributivity;
  `Zerm.standard_periods` says that the arithmetic sentence is true iff for every x some table on 2^m elements has all periods of row 1 greater than x. That is U.
- *Consequence:* the printed Conjecture 1 fails even for Zermelo set theory in place of PA, by the first row of the table above alone. Neither Qi's bound nor the soundness of PA is needed.
- *The argument on paper* is plausible, as far as my reading goes. If U is false, V_{ω+ω} is the model. If U is true, a nonstandard model is built whose arithmetic is controlled by paths of finite
  tables, with a seed that a total period function would contradict by diagonalization; sets are then graphs coded by labels. The stated obstacle to Replacement is where one expects it. I did not
  verify the central sections 4 to 6 (qualification, comprehension, the limit).

**Comparison with LU-A-T3.** Theirs is far stronger in the theory: Z instead of PA. In the form "PA + all true Π⁰₁ sentences does not prove U" ours is a
special case of theirs. Ours says more in one respect: F *eventually exceeds* every provably total function of PA. Theirs gives, for each provably total function h of Z,
only that G exceeds h infinitely often (if U is true); otherwise U would follow in Z from a true Π⁰₁ sentence. The proofs share the
finite tables of Dougherty and Jech, but theirs uses neither patterns nor ordinals. For no. 4 of the literature note (strength of "A_∞ is free") it raises the lower side from "not in PA" to "not in Z". The gap up to
"an n-huge cardinal for every n" stays large. Neither result says that U implies the consistency of the theory in question.

## 5. Is the limit false?

**Exact rule for period 2** [hand; agrees with the computation for 5 ≤ N ≤ 20,000]. For N > 4: τ(1) = 2 ⟺ τ(3) = 3 ⟺ y = 4⋆4 < N and τ(y) divides 4. (1⋆2 = 2⋆2 = 3⋆3 = (4⋆4)⋆4.)
Then τ(2) = 2 too, and 8 does not divide N.

**No congruence rule was found.** For residues modulo 3 to 24 the share of period 2 lies between 0.12 and 0.32, apart from N ≡ 0 mod 8, where it is 0. Among 130,000 families (n ↦ an+b, quadratic, arithmetic
progressions) only 2^m itself keeps a constant period for long; the best progression, N ≡ 32 mod 320, has period 8 at its last 24 members but not throughout.

**Two facts that limit the search** [hand].
1. If U fails, the limit is false (sizes 2^m). So the limit implies U.
2. If 2^m divides N, then τ^{2^m}(1) divides τ^N(1). *Proof:* the projection S_N → S_{2^m} sends 1⋆p = N to 0. So if U holds, a family with bounded periods has a bounded power of 2 in N. All
   sizes with large dyadic part, the only ones that dyadic theory controls, are excluded.

**The sizes 3Q, Q = 2^m ≥ 8** [hand; agrees for m = 3 to 20; the three cases are also in the III-25 notes of logic-lineages]. Let q = τ^Q(1), r = τ^{2Q}(1). Then x = 1⋆(q−1) in S_{3Q} is iQ − 2 for some i, and
- i = 3: τ = q;  i = 2: τ = 2q;  i = 1: τ = q if m is even, q + r if m is odd.

*Proof.* In S_Q, x⋆2 = (x+1)⋆(x+1) = Q, so the period of row x+1, a power of 2, divides x+1. Modulo 4, row 1 is 2, 4, so x ≡ 2 and x+1 is odd. The period is 1, so x+1 = Q−1 modulo Q. In S_{3Q}, row 3Q−1 is constant, row 2Q−1
is 2Q, 3Q, and row Q−1 is Q, 2Q, 3Q. So x⋆2 = (iQ−1)⋆(iQ−1) is 3Q for i = 3; 2Q for i = 2, since the column is odd; and for i = 1 it is 3Q or Q according to Q−1 ≡ 0 or 1 mod 3. After 2Q or Q the row goes on as the shifted first row of S_Q or S_{2Q}. ∎

**Sizes cQ in general.** Row 1 meets multiples of Q exactly at the columns q, 2q, …, so τ^{cQ}(1) = ℓq, where ℓ counts them. Computed: ℓ ≤ 2 for m = 9 (c ≤ 1501), 10 (c ≤ 751), 11 (c ≤ 375), and ℓ = 1 in
about 90 per cent of the cases. **A natural open question: is ℓ = 1 for infinitely many c, for one fixed Q ≥ 4?** That would refute the limit. It stops here: the first period that is not a power of 2 occurs at depth 2Q+1 below the
top (it is 3), and from there on each row depends on c modulo the periods of all higher rows. For a row at fixed depth this gives infinitely many sizes with any given period; row 1 has depth N − 1,
so the size and the depth cannot be chosen independently.

## 6. The lim sup form

- True if U holds. Not touched by section 3 or 4, as other sizes may supply the periods.
- In PA (or ZFC) it is enough to treat the case that U fails, so that τ^{2^m}(1) is constant from some m on. Then other sizes must have arbitrarily large periods. Sizes 3·2^m give at most a factor 2.
  Sizes c·2^m need ℓ unbounded in c, and nothing proved forces even ℓ ≥ 3.
- Largest ℓ computed: 24 for m = 1, 15 for m = 2, 7 for m = 3, then falling. For m = 1 the question is the general one for N = 2c.
- The computed growth is moderate: the largest period up to 131,072 is 36, first at 59,944. If this goes on, no growth argument of Qi's kind can refute provability in PA.
- I have no reason that the lim sup form is as hard as U, and no proof that it is easier.

## 7. Computation

Own programs in `scratch/` (C++, header `lav.hpp`: rows from the top, one period each). Every size from 3 to 131,072 (`census.cpp`); windows of 1201 sizes from 2^18, 2^20, 2^22; sizes c·2^m (`land.cpp`, `pat.cpp`), 3·2^m (`three.cpp`); families (`fam.py`, `res.py`).

| N | share of period 2 | share of periods ≤ 5 | largest |
|---|---|---|---|
| 2^10 to 2^11 − 1 | 0.214 | 0.669 | 28 |
| 2^13 to 2^14 − 1 | 0.191 | 0.649 | 32 |
| 2^16 to 2^17 − 1 | 0.185 | 0.644 | 36 |
| 2^18 + (0 … 1200) | 0.192 | 0.664 | 28 |
| 2^20 + (0 … 1200) | 0.193 | 0.641 | 28 |
| 2^22 + (0 … 1200) | 0.185 | 0.644 | 26 |

An older census to 160,000 is in logic-lineages (III-25) and gives the same picture. The large output files are on the SSD, `~/.cache/logic-unity-scratch/laver-periods`. One small program ran beside the census for a few seconds, against the rule of one process at a time.
