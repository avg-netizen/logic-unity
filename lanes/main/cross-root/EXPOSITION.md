# Ranks of tapes: classes on which they are computed

State of 23 December 2026. The reader should know ordinals, normal functions, the Veblen hierarchy and epsilon numbers, and nothing about this project.

A *tape* is a finite list of finite rows of numbers. A valid tape can have an ordinal, its *rank*, defined by a transfinite recursion. Can the rank be computed from the tape?

**What is proved**, for some classes of tapes:

- For the smallest class, the *recursive class*, a program decides whether a tape belongs to it, returns the rank as a finite term, and compares ranks. All these ranks are epsilon numbers (section 2).
- Larger classes contain more tapes and have more ranks. All are closed under sums, most also under products and powers. Membership is decided by a search, and for most classes a program also returns the rank. The search is proved to end on valid tapes that have a rank, but without a bound (sections 3 and 4).
- There is an ordinal H such that the ranks in the largest classes are exactly the ordinals below H. Each of them has a finite name. The names give an arithmetic, fundamental sequences and Hardy functions (sections 4 and 5).

**What is not proved.** No program here finds the rank of *every* valid tape that has one, not even below H. It is open whether every valid tape has a rank. Tapes outside the classes exist already with four rows (section 7).

**Proofs.** Every result stated here as proved is proved in Lean 4 with mathlib (axioms: propext, Classical.choice, Quot.sound). Lean names stand in square brackets; most are declared in the modules `lean/LogicUnity/CrossRepo/RoadCrossRoot….lean`. Names with `Plain.` belong to definitions that repeat this text as worded; theorems show that they agree with the library.
`RoadCrossRootMain` collects 70 main theorems; the guide to the modules is [`README.md`](README.md).
The examples were run with `lanes/main/agents-2026-12-23/tape-tool/tape.sh`; the outputs are shortened. The functions behind them are proved correct [`answer_means`]; the reading and printing of text is not.

Appendices A to F, for sections 1, 2, 3, 4, 6 and 5, hold the long definitions, the tables and further results.

## 1. Tapes and ranks

**Tapes.** The rows are numbered from 1. A row is a strictly increasing list of natural numbers together with a number, its *step*, which is used in copying. We write `(0,1,2,3,4,5)/3` for a row with step 3, and leave the step out where the length
forces it. The notion is due to Qi ("Notes on Laver tables", arXiv 2501.06733, "basic Laver patterns"). A tape is **valid** if

- it begins with the rows `(0,1,2)(0,1,2,3)`, both with step 1;
- row i has at least three entries and ends in i, i+1;
- the step fits the length: length 2l+1 has step l, length 4 has step 1, and an even length 2l > 4 has step l or l−1.

This is a test on the rows [`valid_iff_syntax`, `Plain.valid_iff`].

**Copying.** Let t be the last row, l its step, and a < b the entries of t at the places l+2 and l+1 from the end. If a = 0, the last row *cannot be copied*. Otherwise *copying* removes t and appends copies of the rows
a, a+1, …, b−1. A copy keeps the step of its row, and each entry x of the row is renamed:

- if x ≥ a, then x is moved up by d − a, where d is the last entry but one of t;
- if x is smaller than the first entry of t, then x stays;
- otherwise x must occur in t, and is replaced by the entry of t that stands l places after x. If some x does not occur in t, the last row cannot be copied.

**Completing.** This is done to a row i of odd length 2l+1 > 3. Let p be the entry before the middle entry of row i. Start with the middle entry, and go from a number x to the third entry from the end of row x,
until a number ≤ p is reached. Let t₁ < … < t_u be the numbers met strictly between the start and this end. If there are none, nothing changes. Otherwise write row i as A, M, i, i+1, with l entries in A and l−1 in M. It is replaced by u+1 rows:

- for r = 1, …, u the row A, t₁, …, t_r, M, i, i+1, …, i+r with step l+r;
- then the row A, t₁, …, t_u, M, i, i+1, …, i+u+1 with step l+u.

In all later rows the entries above i are moved up by u.

**Rank.** Let P be a valid tape. The first rule that applies gives the rank of P [`HasRankRaw`].

1. The tape with two rows has rank 0.
2. If the last row cannot be copied, take the rank of P without the last row.
3. If the last row begins with 0,1,2 and has five entries, take the rank of P without the last row, plus 1.
4. If the last row begins with 0,1,2 and has six entries and step 3, let a be its fourth entry. Remove the row and then repeat m times: append the row (a, n+1, n+2), where n is the present number of rows, and
   copy (without completing). The rank is the supremum over m ≥ 1 of the ranks of the resulting tapes, which must all have one.
5. Otherwise copy, then complete every row of the copy that has odd length greater than 3, from the last such row to the first, and take the rank of the result. Rows inserted on the way are not completed themselves.

The tapes used on the right are the *calls* of P. Under rule 4 call 0 is the tape for m = 1, call 1 the tape for m = 2, and so on; under the rules 2, 3, 5 there is only call 0.
A tape has at most one rank [`hasRankRaw_unique`]. That every valid tape has one is not proved, so it is a hypothesis below where it is needed.

Appendix A has an example for rule 5, and says how these definitions, repeated line by line in Lean, agree with those of the library [`Plain.plainRank_iff`].

**Smallest examples.** Most tapes below begin with the three rows `(0,1,2)(0,1,2,3)(0,1,2,3,4)`, the *stem*, written `S` in the examples. In the program's notation `w` is ω and `e_x` is ε_x.

```
(0,1,2)(0,1,2,3)                       rank: 0         S (0,1,2,3,4,5)/3                   rank: w
S                                      rank: 1         S (0,1,2,3,4,5)/3 (0,1,2,5,6)       rank: w + 1
S (0,1,2,4,5)                          rank: 2         S (0,1,2,3,4,5)/3 (0,1,2,4,5,6)/3   rank: w^w
S (0,1,2,4,5)(3,5,6)                   rank: 4         S (2,3,4,5)                         rank: w^w
(0,1,2)(0,1,2,3)(2,3,4)                rank: 0         (0,1,2)(0,1,2,3)(0,1,2,3,5)         valid: no
```

*Rule 4.* In the tape of rank ω we have a = 3. Appending `(3,4,5)` to the stem and copying gives `S (0,1,2,4,5)`; appending `(3,5,6)` to that and copying gives `S (0,1,2,4,5)(0,1,2,5,6)(0,1,2,6,7)`. Each round doubles the number of rows after the
second, and all of them fall under rule 3. So the ranks are 2, 4, 8, …, with supremum ω.

**Two operations.** A tape is *stable* if completing changes nothing at any of its rows, whatever rows are appended to it. A list D of rows is *isolated* if every row has only entries ≥ 3, or consists of 0,1,2 followed by entries ≥ 3 and has
five entries with step 2, or six with step 3, or at least l+5 with step l ≥ 3. Let B be the tape with two rows.

- *Sum.* Let U be valid and stable with rank x, D isolated, and B followed by D valid with rank y. Append D to U, with the entries of D from 3 on moved up by the number of rows of U less 2. The result has rank x + y [`add_isolated`].
- *ω-pointer.* Let D be isolated and not empty, and B followed by D valid and stable with rank x. Appending the row (0,1,2,3,n+1,n+2)/3 to this tape of n rows gives rank x·ω [`omega_pointer_rank`].

## 2. The recursive class

The tapes of this class are the stem followed by a list U of rows, the *block* of the tape. The rank of a block is the rank of its tape.

**Descriptions.** The terms are built over one constant C, a countable ordinal with ε_C = C that comes from Carlson's patterns of resemblance (appendix B.10). They use normal functions F_0, F_1, … with F_0(a) = ε_a, and over each F_n a hierarchy of Veblen type: normal functions F_n[p,q], for ordinals p and q, with F_n[p,0] = F_n. All values are epsilon numbers. Appendix B.1 defines these functions.

An *expression* is C, or a term `S_n(p, q, c)` with expressions p and q. Its value is the c-th value above p of the function F_n[p,q], counted from 0. A *description* is

- ε_f with f < ε₀, or
- ε_c with a finite sum c of powers of ω. The first exponent in c has the form v + f, where v is the value of an expression and f < ε₀.

The expressions are among the descriptions, since every value v of an expression satisfies ε_v = v. The *rank* of a description is its value, always an epsilon number. A condition, *well formed*, excludes double notations: two well-formed descriptions with the same rank are equal [`Desc.unique`].

**Blocks.** A *jump* is a pattern of rows with a normal function G. Put after a block whose rank is an epsilon number, it leads to the next value of G. The simplest one is the *ε-jump* (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3 at row number j, with G(a) = ε_a. Every other jump used in this class has a number n and two blocks, its *position* and its *coefficient*. If these have the ranks p and q, its function is F_n[p,q].

The blocks of the class are written by finite *trees*. A tree is a *leaf*, that is a block that is read directly, or a *composite*: a smaller tree, the *base*, with a *word* after it. A word consists of jumps, of blocks placed after them, and of rows that point back to earlier places. It has an *amount*, an ordinal. The basic rules are:

- A jump alone has the amount 1. A jump with a block placed after it has the rank of this block as amount.
- Two words after each other have the sum of their amounts.
- A row that points back to the beginning of a word multiplies its amount by ω.

Let the base have the rank z and the word the amount c, a limit ordinal, and let G be the function of its jumps. Then the composite has the rank G(o + c), where o is the least ordinal with G(o) > z [`Plain.row_rank`]. Not every tree has a description. Appendix B has the conditions, words with different jumps, the three kinds of leaves, and all constructors of words.

The **recursive class** consists of the tapes "stem and rows of a tree with a description" [`TreeIn`; `TreeBase` for the block, `Plain.block_iff`].

*Examples.* The first three blocks can be read as leaves. The last one is a composite: the base is the block of C, with z = C; the word is one jump with n = 1 whose position and coefficient are C, and a row that points back to it. So the amount is 1·ω, and the rank is the value number ω of F_1[C,C] above C.

```
S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3                                            (6 rows)    rank: e_0
the same 6 rows, then (3,4,7,8)(0,1,2,7,8,9)/3 (3,4,9,10)(0,1,2,9,10,11)/3            (10 rows)   rank: e_2
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3                        (8 rows)    rank: C
the same 8 rows, then (3,4,9,10)(0,1,2,9,10,11)/3 … (0,1,2,9,31,32)/3                 (31 rows)   rank: S_1(C, C, w)
```

**Decision, rank, comparison.** One program takes any list U of rows. It answers exactly if U is a block of the class [`class_decided`], and the answer is a description of the rank of the tape [`class_rank`; for the rank of section 1, `Plain.class_answer`]. Another compares the ranks of two blocks of the class [`class_compared`].

**Which ranks occur.** An ordinal is the rank of a tape of the class exactly if it is the rank of a description that is well formed and *attained* [`class_ranks`]; these are also exactly the descriptions of trees [`attained_iff`]. "Attained" [`Att`] is a condition on the term. For ε_f with f < ε₀ it says that f < ω^ω or f is a limit; for the others see appendix B.7.
So ε_(ω^ω) is a rank of the class, and ε_(ω^ω+1) is not. C is one, and ε_(C+1) is not, although the 8 rows of C followed by an ε-jump are a valid tape with this rank.

**Canonical and shortest tapes.** Two programs answer exactly on the tapes P of the class [`canonical_total`, `shortest_total`]. The first computes the *canonical tape* of P from the description of its rank. This tape is valid, in the class, and has the rank of P [`canonical_sound`]; two tapes of the class have the same canonical tape exactly if they have the same rank [`canonical_unique`].
The second computes a tape of the class with the rank of P [`shortest_sound`], and no tape **of the class** with this rank has fewer rows [`shortest_in_class`].

```
S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,5,6,7)(3,5,6,7,8)      (7 rows)   rank: e_0   shortest tape: the one with 6 rows above
the tape of C above                                         (8 rows)   rank: C     shortest tape: the tape itself; canonical tape: 13 rows
```

The words "of the class" are needed: ε₀ is also the rank of a valid tape with 5 rows outside the class [`seed_shorter`], and for other ranks the difference has no bound [`shorter_both`; appendix B.8].

Appendix B has more on this class: a polynomial bound for the calls of the program, but not for its time; when two trees write the same rows; and a well-quasi-order on the blocks that respects the ranks.

## 3. The joint class

The recursive class has only epsilon numbers as ranks. The **joint class** [`OrdZ`] is the smallest class of tapes such that

- it contains the recursive class;
- it contains the valid tapes for which rule 5 is never used, at any depth of the recursion; their ranks are below ε₀ and are read by a program [`noteFor_domain`, `noteFor_sound`];
- it contains the tapes with an *assembled* block, defined in appendix C; their ranks are below ε_(ω^ω) [`Assembled.bound`];
- it is closed under the sum and the ω-pointer of section 1, with the conditions "stable", "isolated" and "not empty" stated there;
- if P is valid, rule 2, 3 or 5 leads from P to Q, and Q is in the class, then P is in the class.

Assembled blocks are built from two kinds of simple blocks by appending rows. From blocks with the ranks x and y one gets blocks with the ranks x·y, x^y, x^x and the limit of x, x^x, x^(x^x), …; and from ε_a and y < ω^ω one with the rank ε_(a+y).

**Terms and ranks.** A *normal term* is a sum of powers of ω in the usual order, in which a summand is either the rank d of a well-formed description, or ω^e with a normal term e whose value is not an epsilon number. Every ordinal is the value of at most one normal term. By the *exponents* of the term we mean the e in the summands ω^e, and also the summands d themselves, since d = ω^d.
An ordinal is a rank of the joint class exactly if it has a normal term in which every exponent

- is below ε_(ω^ω), or
- has the form d + n, with n a natural number and d the rank of a well-formed attained description [`ordZ_ranks`].

This is decided by reading the term [`inzB_iff`]. For example C and C·ω = ω^(C+1) are ranks of the class, and C·C = ω^(C·2) is not.

**Decision and rank.** A search takes a number k and a tape P and answers with a term, with "no", or with "k is too small". For every P and k, a term means that P is in the class and that the value of the term is the only rank of P; "no" means that P is not in the class [`ordZ_search_yes`, `ordZ_search_no`; for the rank of section 1, `Plain.joint_right`].
If P is valid and has a rank, the answer is a term or "no" for all large k [`ordZ_search_ends`]; no bound for k is computed. On a tape of the class it is the same term for all large k [`Plain.joint_answer`]. A program returns the order of the ranks of two tapes of the class [`ordZ_compared`].

```
(0,1,2)(0,1,2,3)(2,3,4)                                                    class OrdZ: yes   rank: 0
S (0,1,2,4,5)(2,3,4,5,6)                                                   class OrdZ: yes   rank: e_0
the 8 rows of C, then (0,1,2,9,10)(0,1,2,9,10,11)/3 (9,10,11,12)
      (9,10,11,12,13)(0,1,2,9,13,14)/3 (9,13,14,15)(9,13,14,15,16)         class OrdZ: yes   rank: C + w^(e_0*2)
```

**Canonical tapes.** Every tape of the class has a canonical tape in the class [`canonZ_in`] with the same rank [`canonZ_rank`]. Two tapes of the class have the same canonical tape exactly if they have the same rank [`canonZ_iff`]. It need not be the shortest one (appendix C).

**Arithmetic.** For all P and Q in the class, with ranks x and y, three programs return valid tapes of rank x + y, x·y and x^y [`plusZ_rank`, `mulZ_rank`, `powZ_rank`]. The sum is always in the class [`plusZ_in`]. The product and the power are in the class exactly if x·y and x^y are ranks of the class, which a test on terms decides [`mulZ_iff`, `powZ_iff`]; C·C shows that they need not be [`square_out`].
A result that lies in the class is its own canonical tape [`ops_canon`]. The exact conditions are in appendix C.

## 4. Larger classes

Four more classes, `OrdP`, `OrdW`, `OrdK` and `OrdC`, are defined like the joint class: they contain the tapes for which rule 5 is never used and have the closure properties in its last two points. They differ in their blocks.

**Names.** `OrdK` and `OrdC` have too many ranks for the terms used so far. A name says how to reach a tape of the given rank from a fixed sequence of tapes.

- *The chain.* Let T_n be the 8 rows of C, followed by the jump J_(n+1) of appendix B.2 at row 9; these are 16 + 6n rows. The rank of T_n is the first value of the function F_(n+1) above C [`Plain.T_first`]. The sequence T_0, T_1, … is the *chain* of the ε-jump, and the supremum of the ranks is its *height* H [`Plain.H_lub`].
- *Moves.* The move *cut k* keeps the first k rows of a tape, where k is at least 2 and less than the number of rows. The move *call i* passes to its call i.
- A **name** is a number n with a list of moves. It denotes the rank of the tape that is reached from T_n by these moves [`denotesE`, `Plain.names_eq`].

The ordinals that have a name are exactly those below H [`named_iff`, `Plain.names_iff`]; this is an existence statement. A program computes from any name of an ordinal a *canonical* one [`canN`], and each ordinal below H has exactly one canonical name [`canon_all`].

Below, "reached from the chain" means: reached from some T_n by calls alone, without cuts.

**All classes at a glance.** "Decided" and "compared" mean by a program that is proved correct. "On ranked tapes" means: on valid tapes that have a rank the search ends with yes or no; on every tape an answer is right; no bound for the search is known. Appendix D lists the theorem for each entry.

| Class | Its blocks | Ranks | Ranks closed under x+y, x·y, x^y | Membership | Order of two ranks |
|---|---|---|---|---|---|
| recursive | those of trees with a description | the attained descriptions, all of them epsilon numbers | no | decided on every tape | compared by descriptions |
| joint, `OrdZ` | recursive and assembled | normal terms whose exponents are below ε_(ω^ω) or of the form d + n | x+y yes, by a program; the others no | decided on ranked tapes | compared by terms |
| `OrdP` | those of `OrdZ`, and x·y, x^y, x^x of its blocks | normal terms with attained descriptions only | yes, by programs | decided on ranked tapes | compared by terms |
| `OrdW` | those of `OrdP`, and trees whose parts are such wider blocks | normal terms over a wider set of epsilon numbers | yes, by programs | decided on ranked tapes | compared by terms |
| `OrdK` | those of `OrdZ` and the further blocks of appendix D; also all tapes reached from the chain | all ordinals below H | yes; a program only for x+y | decided on ranked tapes | compared by names |
| `OrdC` | those of `OrdK`, some of the tapes reached from the chain, and x·y, x^y, x^x of its blocks; also all tapes reached from the chain | all ordinals below H | yes, but no program is given | decided on ranked tapes | a program whose answers are right; not proved to answer for all pairs |

**A class closed under products and powers.** The blocks of `OrdP` are formed from blocks of the recursive class and assembled blocks by the operations for x·y, x^y and x^x, where the block for x is not empty in the last two [`OrdP`, `BlkM`]. Its ranks are the smallest set that contains 0, ω and the ranks of the well-formed attained descriptions and is closed under x + y and x^y [`rankP_least`].

**Wider trees.** In the class `OrdW` the trees themselves are more general. Their bases, the positions and coefficients of the jumps, and the blocks placed in words can again be blocks of this wider kind, with conditions on their ranks (appendix D); for instance a block of rank C·C can be placed after a jump.
Its tapes have canonical tapes [`canonW_iff`]. **The programs for this class read a block from its rows [`rdF_eq`].** No bound for the time is proved.

**Classes with names.** The class `OrdK` is the joint class with two additions: all tapes reached from the chain, and the tapes with a *further block*. These are built like assembled blocks, but from other basic blocks and with one more operation. Here and in `OrdC` the ranks are exactly the ordinals below H [`ordK_ranks`, `ordC_ranks`]. Appendix D has the definitions.

**Which class contains which.**

- The recursive class is contained in `OrdZ` [`TreeIn.ordZ`], and `OrdZ` in `OrdP` and in `OrdK` [`OrdZ.toP`, `ordZ_in_ordK`]. `OrdP` is contained in `OrdW` and in `OrdC`, and `OrdK` in `OrdC` [`ordP_ordW`, `OrdP.toC`, `OrdK.toC`].
- Neither of `OrdP` and `OrdK` contains the other [`ordP_ordK`]. Neither of `OrdW` and `OrdC` contains the other, and neither of `OrdW` and `OrdK` [`ordW_ordC`]. `OrdC` is larger than `OrdP` and `OrdK` together [`newT_spec`].
- For the ranks the picture is simpler: they form a chain. The ranks of `OrdZ` are ranks of `OrdP`, these are ranks of `OrdW`, and these are ranks of `OrdK`. Every step is strict [`ordZ_lt_ordP`, `rank_chain`]. All are below H [`rankP_height`, `rankW_height`].
- One more class, `OrdA`, contains both `OrdW` and `OrdC` and is larger than the two together, but its ranks are again exactly the ordinals below H [`OrdW.toA`, `OrdC.toA`, `newA_spec`, `ordA_ranks`].

*Example:* the first 7 rows of the tape of C, and two tapes with 18 rows that differ in the last row only [`epsT_in`, `epsT_outside`, `innT_out`]. The first name says: the first 7 rows of T_0.

```
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)   class OrdZ: no   class OrdK: yes   name of the rank: chain 0, cut 7
17 rows, then (0,1,2,16,18,19)/3                  class OrdZ: no   class OrdK: yes   name of the rank: chain 1, cut 16, call 0, cut 18, call 0, cut 18
the same 17 rows, then (0,1,2,17,18,19)/3         class OrdZ: no   class OrdK: no
```

## 5. Computing with names

The canonical names stand one to one for the ordinals below H, in the same order [`ordIso`], and the order is decided. In this section x, y, u, v are canonical names, or the ordinals they stand for. The programs work by search, without a known bound, and can be slow already at the rank of a tape with 15 rows.

**Arithmetic.** There are programs for x + y, x·n and x·ω [`ord_add`, `ord_nsmul`, `ord_mulW`], for the difference that solves y + z = x if y ≤ x [`ord_sub`, `sub_unique`], and for the question whether x is zero, a successor or a limit [`kindC_spec`]. Every name is split into its *parts*: the powers of ω, in non-increasing order, whose sum it is [`parts_unique`].
For products and powers in general there is no program on names. Appendix F has more operations.

**Fundamental sequences.** The rank of a tape under rule 4 is the supremum of the ranks of its calls. For the canonical name u of a limit ordinal, take the tape that its moves lead to, and apply rules 2 and 5 until rule 4 applies; u[n] is the canonical name for the rank of call n of the tape so reached [`fs`]. For the others let (u+1)[n] = u and 0[n] = 0.

- For a limit u the names u[0], u[1], … increase strictly, and their supremum is u [`fs_strict`, `fs_lub`].
- The choice of the tape does not matter as long as it is reached from the chain: every such tape of the same rank that falls under rule 4 gives the same sequence [`fs_any`]. Other tapes can give other sequences, already for ω [`two_seqs`].
- *Bachmann's property:* if u[n] < v < u, then u[n] ≤ v[m] for every m [`bachmann`].
- Let v be a limit, and let no part of u be smaller than the first part of v. Then (u + v)[n] = u + v[n] [`fs_add`]. Without the condition this can fail [`fs_add_fails`].

*Examples:* ω[n] = 2^(n+1) [`fs_omega`] and (ω^ω)[n] = ω^(2^(n+1)) [`fs_omW`]. No formula is given for epsilon numbers.

**Hardy functions.** These sequences define functions on the natural numbers: h_0(n) = n, h_(x+1)(n) = h_x(n+1), and h_x(n) = h_(x[n])(n) for a limit x [`hardy`]. Each is computed by a program from the name of x. Every h_x is strictly increasing [`hardy_strict`], and if v < u, then h_v(n) < h_u(n) for all n from some number on [`hardy_lt`], but no such number is computed.
For example h_ω(n) = n + 2^(n+1) [`hardy_omega`], and h_(u+v) is h_u after h_v under the condition for sums above [`hardy_add`]. The *fast-growing functions* g_x begin with g_0(n) = n+1; g_(x+1)(n) is the result of applying g_x to n, n+1 times in a row, and g_x(n) = g_(x[n])(n) for a limit x [`fast`]. They too increase and dominate each other in this way [`fast_strict`, `fast_lt`]. Nothing is claimed about theories that prove these functions total.

**How long a tape runs.** Let a tape run with a counter k: apply the rules until two rows are left, and under rule 4 take call k. For every tape with a rank the run ends [`run_ends`]. Let x be the rank, let the tape be reached from the chain, and let the counter start at n.

- If only rule 3 raises the counter, by 1, it ends at h_x(n) [`run_name`].
- If every step raises it by 1, it ends at n plus the number of steps. This is at least h_x(n) [`steps_name`] and, for x ≥ ω, below a value of g_x [`run_chain_name`], but it is not determined by the rank [`full_not_rank`].

For n = 0 and one tape of each rank, built from the stem by sums and ω-pointers, one gets [`small_ranks`, `steps_small`, `run_tapWW`, `run_tapW2`].

| rank | 1 | 2 | ω | ω+1 | ω·2 | ω² |
|---|---|---|---|---|---|---|
| end of the counter if only rule 3 raises it | 1 | 2 | 2 | 5 | 10 | 10 |
| number of steps if every step raises it | 1 | 2 | 3 | 6 | 20 | 135 |

**Comparison with mathlib.** For the ordinals x < ε₀ mathlib has notations, fundamental sequences and fast-growing functions g′_x. The names below ε₀ and these notations are the same order [`noteIso`]. For a limit x < ε₀ the ordinal x[n] is member 2^(n+1) − 1 + s, counted from 0, of mathlib's sequence for x. Here s is 0 or 1, depends on x only, and is computed by a program [`fs_note`].
For ω ≤ x < ε₀ the functions have the same index: g′_x(n+1) ≤ g_x(n) + 1 and g_x(n) < g′_x(2^(n+1)) [`fast_between`]. Let a tape of rank ω^a, ω ≤ a < ε₀, be reached from the chain, and let every step raise the counter. Then the run ends between g_a(n) and g_a(2^(m²+3m+4)), with m the larger of n and the number of rows [`run_power`]. For more see appendix F.

## 6. Names at other bases

The ε-jump can be replaced by other patterns of rows. Let F be a normal function whose values are epsilon numbers. A *supported base* for F is, roughly, a pattern that leads from any block whose rank is an epsilon number to the next value of F. The ε-jump is one, for a ↦ ε_a. A supported base for F yields one for the function that enumerates the fixed points of F [`Jumps.derivative`]. Each supported base has its own chain and its own names.

Three programs look for names over such bases. Each takes a tape and a number that limits the search. If it answers, then the tape is valid and has a rank, and the answer is a name of it [`nameB_right`, `nameN_right`, `nameP_right`]. Each has a class of tapes on which it gives one and the same name whenever the limit is large enough [`nameB_answers`, `nameN_answers`, `nameP_answers`]. One of them, for example, names a tape with 10 rows whose rank is the first fixed point of a ↦ ε_a. Appendix E has definitions, classes and examples.

## 7. What is not known

"Open" and "not known" refer to this project, not to the literature.

- **The main question.** It is open whether there is a program that takes a tape alone, halts whenever the tape is valid with a rank below H, and then returns a name of the rank.
- **Tapes without a rank.** Whether there are valid tapes without a rank is not settled here, and no program here says of a tape that it has none.
- **Tapes outside the classes.** For `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3` the program answers "no" for every class it asks about, up to `OrdA`, which contains all the others [`four_out`], and gives neither a rank nor a comparison.
- **The largest classes.** There is no proof that the comparison for `OrdC` answers for every pair of tapes, and no program that names every tape of `OrdC`. The same holds for `OrdA`.
- **The class `RestK`** of certain tapes that end with a row as in rule 4. No program is known that decides it. The last tape of section 4 is in it [`innT_rest`], and the rank of this tape is known [`innT_outside`].
- **Epsilon numbers.** Those from ε_(ε₀) on and below C are not ranks of the recursive class [`class_ranks`]. They are ranks of valid tapes [`named_iff`], but the theorem does not produce the tapes; for the first fixed point of a ↦ ε_a we have one [`zeta_rank`]. It is open whether every epsilon number between C and H is the rank of a block in the sense of appendix E.
- **Running time.** For the recursive class there are bounds on calls, not on time; for the searches in the larger classes there is none.
- **Least length.** The least number of rows among *all* valid tapes of a given rank is not known, not even for ε₀. It is known within the recursive class, and among the tapes reached from the chain for the ranks ω^v with v < ε_(ω^ω) [`family_least`].

# Appendices

## A. To section 1

**The same in Lean.** The module `RoadCrossRootPlain` repeats section 1, up to the examples, line by line as definitions of its own (`Valid`, `copy`, `complete`, `PlainRank`, `call`), without the operations used in the rest of the library.
They agree with the library on every valid tape: copying, if there are more than two rows [`Plain.copy_eq`], completing a row of odd length greater than 3 [`Plain.complete_eq`], all calls [`Plain.call_eq`], and the rank [`Plain.plainRank_iff`].
On tapes that are not valid they can differ: `(0,1,2)(0,1,2,3)(0,1,2,4,5)` with step 1 in the last row has rank 1 by the rules above and rank 0 in the library [`Plain.invalid_differs`].

*Rule 5.* In `S (2,3,4,5)` the last row has step 1, a = 3, b = 4. Copying turns row 3 into the new row 4: `(0,1,3,4,5)`. For completing it, p = 1 and the start is 3; row 3 leads from 3 to 2, and row 2 from 2 to 1. So 2 is inserted, and row 4 is replaced by
`(0,1,2,3,4,5)/3 (0,1,2,3,4,5,6)`. Now the last row has a = 2, b = 3, and copying turns it into `(3,4,5,6)`. Copying once more gives `(0,1,2,4,5,6)/3`: this is the tape above it in the table of section 1. (The tape `(0,1,2)(0,1,2,3)(2,3,4)` grows at first, and reaches the tape with two rows after 19 calls.)

**The two operations in Lean.**

The definitions of the sum and the ω-pointer, too, are repeated in Lean as worded, and the two rank statements are proved for them [`Plain.sum_rank`, `Plain.pointer_rank`]; the resulting tapes are valid. On a valid tape "stable" has the same meaning if the words
"whatever rows are appended to it" are left out [`Plain.stable_self`]. Completing is meant here at the rows of odd length greater than 3.

## B. To section 2: the recursive class

### B.1 Descriptions

**Descriptions.** A description is a finite term whose value, its *rank*, is an epsilon number [`Desc.rank`]. It is built over one constant C, a countable ordinal that is
explained in B.10. Of C we use here only that ε_C = C [`expr_fixed`] and ε_(ε₀) < C [`core_gap`]. An *expression* is C or `S_n(p, q, c)` with expressions p, q and a sum c. A *sum* is a finite sum of powers of ω in the usual order, possibly empty. Each
exponent is an f with 0 < f < ε₀, given by its Cantor normal form, or v + f with v the value of an expression and 0 ≤ f < ε₀. A description is

- ε_f with f < ε₀, or
- ε_c with a sum c whose first exponent has the form v + f. For c = ω^C = C this is C itself.

So in a description c is a limit ordinal ≥ C; in an expression c can also be 0 or a limit below C. The values of `S_n(p, q, c)` come from a hierarchy of Veblen type. For a normal function G with G(0) > 0 and ordinals p, q let G[p,q] be the following normal function: G[p,0] = G, and for q > 0 it enumerates the common fixed points of all functions
G[p,b] and z ↦ (G[p,b])[r,z](0), with b < q and r < p. For p = 0 this is the usual Veblen hierarchy over G. Let F_0(a) = ε_a, and let F_(n+1) enumerate the fixed points z of F_n such that F_n[r,z](0) = z for every r < z.
Then `S_n(p, q, c)` is the c-th value above p, counted from 0, of the function F_n[p,q]. The clauses for G[p,q] have exactly one solution [`Plain.sec_levels`, `Plain.levels_unique`], and so have those for the F_n [`Plain.stages_exist`, `Plain.stages_eq`].

A description is *well formed* if in addition the numbers n do not decrease from outside to inside and a condition on each `S_n(p, q, c)` excludes double notations; two well-formed descriptions with the same rank are equal [`Desc.unique`].

### B.2 Jumps

**Placing.** To *place a block V over a, from row k on*, means to append the rows of V, the first of them as row k, with these changes: 0, 1, 2 stay, 3 becomes a, and an entry x ≥ 4 becomes x + k − 4 [`Plain.place`]. A row (0,1,2,p,k,k+1)/3 with the number k *points to* p.

**Jumps.** A *jump* is a pattern of rows that can stand at any row number j > 3. (In the modules it is called a step; this has nothing to do with the step of a row.) The *ε-jump* J_0 is (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3; it leads from an epsilon number to the next one [`epsilon_jump`].
J_(n+1) is J_n followed by six rows. With k the first row number after J_n they are

```
(3,4,j,k,k+1)/2 (0,1,2,j,k+1,k+2)/3 (3,4,j,k,k+2,k+3)/3 (0,1,2,j,k+3,k+4)/3 (3,4,j,k+2,k+4,k+5)/3 (0,1,2,j,k+5,k+6)/3
```

Every other jump of the class has a number n and two trees P and Q, its *position* and its *coefficient*. It is J_n, then the first four of these six rows, then P placed over k+2, then Q placed over k [`Plain.step_ins`]. The ranks p of P and q of Q have to be values of expressions. The *function* G of this jump is F_n[p,q], and that of the ε-jump is a ↦ ε_a.

### B.3 Trees

**Trees** [`Tr`]. A tree is one of the following.

- A *leaf*: a block whose description is found directly, not from smaller trees. There are exactly three kinds [`Plain.leaves_iff`]: the assembled blocks of appendix C whose rank is an epsilon number, the *written blocks* of level 0, and the *computed blocks*. The last two kinds are defined in B.5; their ranks are values of expressions.
- A *composite*, made from a tree (the *base*), a jump and a word. Let j be the first row number after the base. The rows are the base, the word at j, and then either nothing, or a *closing row*, which points to j, or a closing row and one more row, which points to the closing row [`Plain.rows_row`].
- A base followed by (3,4,j,j+1), a row that points to j, and a row that points to this last one [`Plain.rows_stub`]. From the rank ε_a of the base this leads to ε_(a+ω^ω).

### B.4 Words

**Words** [`Wd`]. A word has a list of rows for every row number j at which it can start, and an *amount*, an ordinal that need not exist. In the table a, b, c are words with amounts x, y, z, X is a block, and E_0(u) = u, E_(m+1)(u) = ω^(E_m(u)). A product stands for an amount only if its first factor is not 0.

| Constructor | Rows | Amount |
|---|---|---|
| `one` | a jump | 1 |
| `put`, `sm` | a jump, then X placed over j (X is a *letter*) | the rank of X |
| `cat` | a, then b | x + y |
| `cap` | a, then a row that points to j | x·ω |
| `ovr` | a, then X placed over j | x·(rank of X) |
| `hi` with N ≥ 0 | a word a₁ a₂ … of at least N+3 parts, then N+3 rows: they point to the starts of the parts N+2, N+1, …, 1, and the last one to the start of part N+3 | x·ω^(E_N(ω^ω)), x for the whole word |
| `mk` with v ≥ 0 | a, then v+1 rows that all point to one *cut* of a | x·ω^(E_m(ω^(r+v+1))) |
| `inn` | a, then a row that points to j, then a row that points to this row | x·ω^ω |
| `ptr` | a, b, then a row that points to j and one that points to the start of b | (x+y)·ω^ω |
| `nst` | a, b, c, then rows that point to the starts of b, a, c, in this order | (x+y+z)·ω^(ω^ω) |

Each line is a theorem [`Plain.rows_one`, …, `Plain.rows_mk`; `Plain.amount_one`, …, `Plain.amount_mk`]. For `put` the letter X is a tree whose rank is the value of an expression. For `sm` and `ovr` it is a *small block*: an assembled block (appendix C) with rank below ε₀ [`Plain.small_iff`], and for `ovr` the rank must not be 1.
A *cut* of a is the start of the second word of a `cat` inside a that lies under at least one closing row of a `cap`; the outermost of these closing rows has to point to the start of a. The number of different starts to which these closing rows point is m+1, and r is the number of rows that an earlier `mk` has already added for the same cut (exactly: [`Wd.dS`, `Wd.dep`]).

### B.5 The other leaves

**Written blocks** [`Plain.Written`]. These blocks are built from the block of C with jumps and with rows that point back. For each n there are the written blocks *of level n*, given by these rules:

- The block of C, that is the 8 rows of C without the stem, is written, of every level.
- A written block of level n+1 is also one of level n.
- Let P and Q be written blocks of level n. Then P, followed by the jump with the number n, the position P and the coefficient Q, and by any list of items, is a written block of level n. An *item* is either this same jump again with a written block of level n placed over its start, or one row that points to the start of an earlier item.

The program `describe` computes the descriptions of the written blocks of level 0, and it answers on no other blocks [`Plain.written_iff`].

**The rank of a written block** [`Plain.WRank`]. The block of C has the rank C. Now let a block consist of P, the jump and a list of items, as above. Let p and q be the ranks of P and Q, G the function F_n[p,q], and o the least ordinal with G(o) > p. The rank is G(o + y), where y is what the list of items *adds* [`Plain.Adds`]:

- The empty list adds 0.
- If a list adds x, then with one more item, the jump with a block of rank r placed over its start, it adds x + r.
- Let the last item be a row that points to the start of item i, and let t be the part of the list from item i up to, but without, this row. The list adds the supremum of what the following lists add: remove the last row, and write t once, twice, three times, and so on, one after the other. In each copy the rows that pointed into t point to the same place of the copy; the others point where they did.

Often no limit is needed. Let s be the part before t, let it add x, and let no row of t point to an item of s. If t alone adds z, then the list with its last row adds x + z·ω [`Plain.adds_closed`]. In particular a row that points to the first item multiplies by ω [`Plain.adds_first`].
*Example* for the other case: two blocks of the ranks x and y, each after its jump, then a row that points to the first item, then a row that points to the second. This list adds (x+y)·ω^ω [`Plain.adds_example`].

These rules give exactly one ordinal for every written block of level 0. It is the value of the description that `describe` computes [`Plain.written_rank`], and the rank of section 1 [`Plain.wrank_iff`].

**Computed blocks** [`Plain.Computed`; `Plain.computed_iff`]. Each has a *level* and a *height*, and each except the first has a *position*. The first is the block of C, with level 0 and height 0. Now let P and Q be computed blocks of the levels n and k. The next block, with the position P, consists of these rows:

- the block of C, then n+1 times J_1 without its last row;
- then h times the following, j its first row number: the ε-jump, the first four of the six rows above with k = j+2, P placed over k+2, and the row (3,4,j,k,m,m+1)/3, m its own number;
- then the jump with the number 0, the position P and the coefficient Q.

Its level is n+1 and its height is h. It is formed in three cases only. If k ≤ n, then h = 0. If k = n+1 and the position of Q has the same rank as P, then h is the height of Q plus 1. If k = n+1 and the position of Q has a smaller rank than P, then h = 1.
With p and q the ranks of P and Q, the rank of the new block is the least value of F_0[p,q] above p [`Plain.computed_rank`]. For P = Q = C the block has 28 rows and the tape 31, the rank is `S_0(C, C, 0)`, and `describe` does not read this block.

### B.6 Amounts and descriptions of composites

**Amounts with several jumps.** Every constructor except `cat` carries a jump, and the amount of a word is computed for the description D of a block and for a jump s. A part that carries s itself counts as in the table. For a part that carries another jump s′, first its own amount is computed, for s′. If s is the ε-jump, the word then has no amount [`Plain.other_none`].
Otherwise let s have the number n and the ranks p, q. Call w *under* s if w ≤ (rank of D), or w < p, or w < q. The part counts 0 if

- s′ is the ε-jump, or (n′, p′, q′) comes before (n, p, q) in the lexicographic order and p′ and q′ are under s; and
- if the first exponent of its amount has the form v + f with the value v of an expression, then v is under s.

If this fails, the word has no amount [`Plain.other_eps`, `Plain.other_ins`].

**Descriptions of composites.** Let D be the description of the base, s the jump, G its function, and o the least ordinal with G(o) > (rank of D). If the word has the amount c for D and s, the rank of the composite is G(o + c), G(o + c·ω) or G(o + c·ω^ω), for no, one and two rows after the word [`Plain.row_rank`]. The composite has a description exactly if [`Plain.row_isSome`]

- the base has a description, the jump is defined, and c exists and is not 0;
- if there is no row after the word, then its last part carries s, and c has no summand 1;
- if s has a number n, then n is at most the first number in p, in q, and in each expression v that occurs in an exponent v + f of the added sum c, c·ω or c·ω^ω. (The constant C has no number.)

In a variant of the composite [`Tr.big`] the word contains, as the letter of a `put` or as position or coefficient of the jump of a `one`, `put` or `sm`, a tree X whose rank is the value of an expression and is at least that of the base. Then D is the description of X instead of that of the base. If there is no row after the word, the word must not be `one`, `put`, `sm` or `cat`.

### B.7 Number of calls, and which ranks occur

**Number of calls.** On a list of r rows, in the class or not, `treeB` makes at most 4·(r+1)³ tests of the two basic kinds, whether a list of rows is a small block (rank below ε₀) and whether it is a leaf [`tbsOf_calls`]. With the calls inside these tests, counted once for each list tested, the number is at most
216·(r+3)¹⁰ [`litAll_calls`]. That each such test is counted is read off the program text. **These bounds count calls. They are not bounds on running time:** other work is not counted.

**Which ranks occur.** By section 2 the ranks of the class are the ranks of the well-formed attained descriptions. "Attained" means:

- ε_f with f < ε₀ is attained if f < ω^ω or f is a limit;
- ε_c of the second form is attained if, for every part `S_n(p, q, c′)` of it with an empty sum c′, no exponent f < ε₀ stands alone in a sum inside p or q.

It follows that ε_(ω^ω) is a rank of the class, and that ε_(ω^ω+1) and ε_(C+1) are not. But the 8 rows of C followed by an ε-jump are a valid tape of rank ε_(C+1). (These consequences are checked in Lean outside the library, in `Gap5.lean` and `Extra.lean` in the `scratch` folders of `agents-2026-12-23/exposition` and `exposition-review`.)

### B.8 Shorter tapes outside the class

The following tapes are outside the class [`half_not_class`, `seed_not_class`], and nothing here says that they are the shortest of all.

- For every m > 0 there is a valid tape of rank ε_(2m) with 2m+7 rows, while the class has a tape of this rank with 4m+6 rows and none with fewer [`shorter_both`]. So the difference has no bound.
- There is a valid stable tape of rank ε₀ with 5 rows; the class needs 6 [`seed_shorter`].

```
S (0,1,2,4,5)(2,3,4,5,6)                                                    (5 rows)   recursive class: no   rank: e_0
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(3,4,7,8)(0,1,2,7,8,9)/3 (7,9,10)     (9 rows)   recursive class: no   rank: e_2
S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3 (3,4,7,8)(3,4,6,7,8,9)/3         (8 rows)   recursive class: no   rank: e_(w^w)
```

*In the joint class.* For every f < ω^ω except ω and ω² the joint class has a tape of rank ε_f with fewer rows than the shortest tapes of the recursive class with this rank [`low_save`]. In the tapes used for this the last row can be copied and stands for several rows. Two kinds of such rows are:

- *Repeating:* the tape without this row ends in equal groups of rows, and the row writes some of them once more. The tape of rank ε₂ above is of this kind [`eps_joint`, `digits_save`].
- *Moving:* the row (s,a,b,u,n+1,n+2)/3 after n rows writes the rows a, …, b−1 once more, and puts them over the row u instead of s, under conditions on these numbers and rows [`move_joint`]. At ε_(ω^ω) this gives 8 rows, where the recursive class needs 9 [`omega_joint`, `tape8_joint`]; this is the last tape above. Let f be the tower ω^(ω^(…)) of i+1 letters ω, with i = q+k and 2 ≤ k < q. Then the recursive class needs i+9 rows for ε_f, and the joint class has a tape with q+10 [`tower_joint`]. So this kind alone also gives differences without a bound [`tower_gap`].

For the joint class no least number of rows is proved.

### B.9 Trees, words and rows

**A tree for a tape.** The program `treeB` answers exactly on the blocks U of the class. The answer is a tree that has the rows U and the description found by the first program of section 2 [`tree_of_tape`].

**Different trees with the same rows.** A normal form is computed from the rows alone. The rows can be read back from it [`normal_form_rows`], and it is the normal form of every tree with a description and these rows [`trees_unique`]. So two trees with descriptions have the same normal form exactly if they have the same rows [`trees_share_form`].

Now words. The *canonical form* of a word at j is written with four constructors only: the rows of a jump; two words after each other; a word followed by a block X placed over its start; a word followed by rows that point to one cut [`Co`]. Three rules bring it about: sums are bracketed to the right,
two blocks X, Y placed one after the other become one, X with Y placed over 3 after it, and two groups of rows to the same cut become one group. Two forms that satisfy a condition [`Co.Ok`], as those of words with amounts do, have the same rows exactly if these rules join them [`Rw_iff`]. Now fix a row number j > 4 at which words are placed.

- Two words that have amounts, each for its own description and jump, write the same rows exactly if their computed canonical forms at j are equal [`words_unique`].
- For a fixed description of a block and a fixed jump, words with the same rows have the same amount, as far as they have one [`amount_unique`]. If it is not empty, the rows also determine the jump: it is the largest one in the canonical form of these rows [`markers_forced`].

**Needed constructors.** Words have eleven constructors [`Wd`]. A set of them is *enough* if every tree with a description has the same rows as one that uses, at every depth, only word constructors of the set. This holds exactly if the set contains `put`, `cat`, `cap`, `ovr`, `hi`, `mk`, and `one` or `sm` [`constructors_needed`]. No program for the translation is given.

**A well-quasi-order.** A block U *is covered by* a block V if both are in the class and the canonical tree for U embeds in that for V [`cov`]. The embedding is like that of Kruskal's theorem, with extra clauses for leaves and words [`Tr.le`]. This is decidable.

- In every infinite sequence of blocks of the class some block is covered by a later one [`class_wqo`]. How early this happens is not said.
- If U is covered by V and the tapes have ranks x and y, then x ≤ y [`cover_rank`].
- A finer decidable relation asks in addition for embeddings of the rows and of the normal forms [`covF`]. It has the same property for infinite sequences [`finer_wqo`], and on the blocks of the class it is a partial order [`finer_order`].

*Example:* there is a tape with 49 rows that also has the rank `S_1(C, C, w)`. It and the tape with 31 rows in section 2 cover each other, so `cov` is not antisymmetric. It is covered by a tape with 57 rows and the larger rank `e_(w^(S_1(C, C, w) + 1))`, but not conversely.

### B.10 The constant C

**The constant C.** It comes from Carlson's patterns of resemblance of order two and is defined without tapes. The Lean names in this section belong to the library `Alexander313.Carlson`, which the project imports. Two relations between ordinals a ≤ b are defined by recursion on b [`R1`, `R2`]. *a ≤₁ b* means: for every finite set F of ordinals below b there is a map from F to the ordinals below a
that leaves the members of F below a fixed, is strictly increasing, and preserves both relations. *a ≤₂ b* means that there is always such a map which also sends each y in F with a ≤ y ≤₁ b to an ordinal ≤₁ a, and that every finite structure with two relations that can be mapped, increasingly and with its relations preserved, onto a fixed finite set
of ordinals below a together with finitely many ordinals arbitrarily high below a, can be mapped in the same way with b instead of a. A *pattern* is a finite linear order with two relations that satisfy a short list of closure conditions [`IsPattern`]. Every pattern has a copy in the ordinals that is least at each of its points [`exists_minimal_copy_in_core`]. C is the set of all ordinals that occur in these least copies:
they form an initial segment of the ordinals, so a < C holds exactly if a occurs in one of them [`coreBound`, `corePoint_iff_lt_coreBound`]. C is countable [`coreBound_lt_omega_one`].

## C. To section 3: the joint class

**Assembled blocks.** Two kinds of blocks U are *basic*. In the first the tape "stem and U" is valid and has a rank, and every row of U has the form (0,1,2,p,j,j+1)/3 with p ≥ 3; U may be empty. In the second this tape is reached by calls from one of the tapes T_n of section 4 and has a rank below ε_(ω^ω), and every row of U
either has only entries ≥ 3 and at least l+3 of them, l the step, or consists of 0,1,2 and three entries ≥ 3 and has step 3. Now let U and V be assembled with ranks x and y, and let j be the first row number after U. The following blocks are assembled, where U is not empty in all lines but the first.

| Rows | Rank |
|---|---|
| U, then V placed over 3 | x·y |
| U, then V placed over 4 | x^y |
| U, then (3,4,j,j+1) | x^x |
| U, then the ε-jump at j | the limit of x, x^x, x^(x^x), … |
| U, then the ε-jump at j, then V placed over j; here x = ε_a and y < ω^ω | ε_(a+y) |

**The same in Lean.** `Plain.Assembled` and `Plain.Joint` repeat these definitions as worded, with the operations of section 1; for the recursive class `Plain.Joint` takes the blocks of appendix B. They agree with the library, the assembled blocks with the same ranks [`Plain.assembled_iff`, `Plain.joint_iff`].

**More on canonical tapes.** Every normal term has a tape, computed from it, which is valid and has the value of the term as rank, whether or not this rank occurs in the class [`tapeZ_rank`]. The tape is in the class exactly if the condition on the exponents holds [`tapeZ_iff`]. The canonical tape of a tape P of the class is the tape of the normal term of its rank. It is in the
class [`canonZ_in`], has the same rank [`canonZ_rank`], and is its own canonical tape [`canonZ_idem`]. Tapes of the class have the same canonical tape exactly if they have the same rank [`canonZ_iff`]. It need not be shortest: a tape of the class with rank 4 has 5 rows and its canonical tape 6 [`four_short`]; one with rank ω^ω has 4 rows and its canonical tape 5 [`power_short`].

**When sum, product and power are in the class.** P and Q are in the class and have the ranks x and y.

- The sum is always in the class [`plusZ_in`].
- The product is in the class exactly if x·y is a rank of the class [`mulZ_iff`]. This holds exactly if x < ε_(ω^ω), or every exponent e in the normal term of y satisfies e < ω or a + e = e, with a the leading exponent of x [`mul_rank_iff`]; for example if y < ω^ω [`mul_rank_fin`].
- The power is in the class exactly if x^y is a rank of the class, which is decided by a test on terms [`powZ_iff`]. If x, y < ε_(ω^ω), it is one [`pow_rank_low`]. If x ≥ ε_(ω^ω), it is one exactly if y = 0, y = 1, or y > x is the rank of a well-formed attained description [`pow_rank_big`]. So x·x is then not a rank of the class [`square_out`].

## D. To section 4: the larger classes

**`OrdP`.**

- An ordinal is a rank of `OrdP` exactly if it has a normal term in which every description, also inside exponents, is attained [`ordP_ranks`]. These ranks are the smallest set that contains 0, ω and the ranks of the well-formed attained descriptions and is closed under x + y and x^y [`rankP_least`]. The joint class has fewer ranks [`ordZ_lt_ordP`].
- For P and Q in `OrdP` with ranks x and y, three programs return tapes **of `OrdP`** with the ranks x + y, x·y and x^y, without any condition [`sumP_spec`, `mulP_spec`, `powrP_spec`].
- Comparison and canonical tapes are as for the joint class [`cmpP_spec`; `canonP_in`, `canonP_rank`, `canonP_iff`, `canonP_idem`]. On a valid tape with a rank a search decides whether the tape is in `OrdP` [`ordP_ends`]; no bound for it is computed.
- `Plain.ClassP` repeats the definition of the class as worded, and agrees with the library [`Plain.classP_iff`]. In the terms of section 1: if P is in the class, a program gives one and the same term for all large k, and the value of this term is the only rank of P [`Plain.classP_answer`]. For every tape and every k, a term that it gives means that the tape is in the class and has the value as its only rank [`Plain.classP_right`]. The order of two such terms is the order of the ranks [`Plain.classP_compare`].

*Example:* the canonical tape of C has 13 rows. The programs give 14 rows for C·ω, in the joint class; 23 rows for C·C and 15 rows for C^ω, both in `OrdP` and not in the joint class.

**Further blocks** [`Plain.Further`], for `OrdK`. Two kinds are basic: the blocks of the recursive class with a rank ε_f, f < ε₀; and the blocks U for which every row has the form (0,1,2,p,j,j+1)/3 with p ≥ 3 and the tape "stem and U" is valid and has a rank. From further blocks the operations of the table in appendix C form further blocks, with the ranks given there; in the last line y < ε₀ is allowed now. There is one more operation:
if U has the rank ε_a and V the rank ω·y < ε₀, then U, then (3,4,j,j+1), then V placed over j, is a further block of rank ε_(a+y). A program reads exactly these blocks and gives their ranks [`Plain.further_iff`].

**The class `OrdC`** contains both `OrdK` and `OrdP` [`OrdK.toC`, `OrdP.toC`], and its ranks are those of `OrdK` [`ordC_ranks`]. It is defined like `OrdK`, with more blocks: all those formed by the operations for x·y, x^y and x^x, as for `OrdP`, from the blocks of `OrdK` and the blocks U whose tape "stem and U" is reached by calls from some T_n and whose rows have the forms allowed for the second kind of basic blocks in appendix C.

**Results for `OrdK`.**

- A search with a number k answers yes, no, or "k is too small". On a valid tape with a rank it answers yes or no for all large k [`ordK_search_ends`]; no bound for k is computed. On every tape a yes and a no are right [`ordK_search_right`].
- Every tape of the class has a rank, and a program returns a name of it [`ordK_named`]. For two tapes of the class a program returns the order of the ranks [`ordK_compared`].
- `Plain.ClassK` repeats the definition as worded and agrees with the library [`Plain.classK_iff`]. In the terms of section 1: if P is in the class, it has exactly one rank, and for all large k the program gives a name of it [`Plain.classK_answer`]; the names for different k may differ. On every tape and for every k, a name that it gives is a name of the only rank [`Plain.classK_right`], and from two such names the order of the ranks is computed [`Plain.classK_compare`].

**Results for `OrdC`.** `Plain.ClassC` repeats the definition and agrees with the library [`Plain.classC_iff`]. Here less is proved.

- Every tape of the class has exactly one rank, and it is below H [`Plain.classC_rank`]. A search decides on valid tapes with a rank whether the tape is in the class; on every tape its answers are right [`Plain.classC_search`].
- A second name program, with a fixed table, answers on all tapes of `OrdK` for some k. Where it answers, on any tape, the name is right [`Plain.named_spec`]. Call these tapes *named*.
- A program compares two tapes P and Q. Every answer is the order of the ranks [`Plain.classC_compare`]. It answers for some k exactly if P and Q are both named, or both in `OrdP`, or one is in `OrdP`, the other is named, and the rank of some tape that is both in `OrdP` and named lies between their ranks or is equal to one of them [`Plain.classC_compare_iff`]. That one of these cases holds for all pairs of tapes of `OrdC` is not proved.

**More on `OrdW`.** Its ranks are the values of the normal terms that pass a test [`ordW_ranks`], and also a least set with certain closure properties [`rankW_least`]. The blocks are described by the trees `Bl` with their words `Ww`, and `WideT` says that a list of rows is written by such a tree with a rank. The epsilon numbers among the ranks are no longer only those of attained descriptions: for a sum c of powers ω^e, where every e is itself a rank of the class and is below ε₀ or at least C, ε_c is a rank too [`rankW_least`].
Some restriction on the exponents is needed: ε₀ is a rank of `OrdW`, and ε_(ε₀) is not [`not_eps_closed`]. Three tapes separate the classes: one with 12 rows is in `OrdW` and not in `OrdC` [`stubP_out`]; one with 18 rows and the rank ε_(ω^(C·2)) is in `OrdW` and not in `OrdC`, and its rank is no rank of `OrdP` [`wideP_out`]; and one of the chain is in `OrdK` and not in `OrdW`, nor is its rank a rank of `OrdW` [`selfT_outW`, `zr_outW`].
The programs for `OrdW` are first defined by a search through all trees below a bound, which is of no practical use. The program `rdF` finds the same answer from the rows [`rdF_eq`] (tapes with 12 to 36 rows took between 0.03 and 25 seconds in the runs made), and the programs for membership, term, canonical tape, comparison, sum, product and power use it [`termWF_eq`, `cmpWF_eq`]. With a number k as limit, `runW` answers with the canonical tape for all large k exactly on `OrdW` [`runW_sound`, `runW_found`].

**The class `OrdA`** is defined like `OrdC`, but the blocks from which x·y, x^y and x^x are formed can also be those of `OrdW`. Its membership is decided on valid tapes with a rank [`decOrdA`]. One tape with 24 rows is in `OrdA` and in neither `OrdC` nor `OrdW` [`newA_spec`]. A program compares two tapes, and every answer is right [`cmpJ_spec`]; it is not proved to answer for all pairs of tapes of `OrdA` [`cmpJ_iff` says when it does]. No program is given that names all its tapes.

**Theorems for the table in section 4.** `Desc.rank_eps` says that all ranks of the recursive class are epsilon numbers. So they are not closed: ε₀ + ε₀, ε₀·ε₀ and ε₀^ε₀ are not epsilon numbers.

| Class | Ranks | Closed under x+y, x·y, x^y | Membership | Order of two ranks |
|---|---|---|---|---|
| recursive | [`class_ranks`] | no [`Desc.rank_eps`] | [`class_decided`] | [`class_compared`] |
| `OrdZ` | [`ordZ_ranks`] | [`plusZ_in`]; no [`square_out`, `pow_rank_big`] | [`ordZ_search_ends`, `ordZ_search_yes`, `ordZ_search_no`] | [`ordZ_compared`] |
| `OrdP` | [`ordP_ranks`] | [`sumP_spec`, `mulP_spec`, `powrP_spec`] | [`ordP_ends`, `Plain.classP_search`] | [`cmpP_spec`] |
| `OrdW` | [`ordW_ranks`] | [`addW_spec`, `timW_spec`, `powW_spec`] | [`ordW_ends`, `decWF`] | [`cmpW_spec`, `cmpWF_eq`] |
| `OrdK` | [`ordK_ranks`] | [`height_add`, `height_mul`, `height_opow`]; program for x+y [`sumK_spec`] | [`ordK_search_ends`, `ordK_search_right`] | [`ordK_compared`] |
| `OrdC` | [`ordC_ranks`] | [`height_add`, `height_mul`, `height_opow`] | [`Plain.classC_search`] | [`Plain.classC_compare`, `Plain.classC_compare_iff`] |

The three theorems on H say that sum, product and power of ordinals below H are below H. That programs are not given, that no bound is known, and the entries "not proved" have of course no theorem.

## E. To section 6: names at other bases

The ε-jump can be replaced by other jumps. Let F be a normal function whose values are epsilon numbers, and let T assign a list of rows to each row number. A block means here a list of rows of certain forms whose tape is valid, stable and has a rank, with a computation in which rule 2 never occurs. **T is a supported base for F** [`Jumps`] if

- for j > 4 the list T(j) begins with the row (3,4,j,j+1), and T(j+d) arises from T(j) by moving up the entries from c on by d, for every c with 4 < c ≤ j;
- appending T(j), j the next row number, to any non-empty block whose rank is an epsilon number z gives a block whose rank is the next value of F above z.

The ε-jump is a supported base for a ↦ ε_a [`epsilon_jump`]. From a supported base for F one constructs one for the function that enumerates the fixed points of F [`Jumps.derivative`]. Every supported base T has its own chain T_0, T_1, … and its own names, defined as in section 4 with F_0 = F. All statements of this appendix are about a supported base T.

**Programs for names.** Three programs `nameB`, `nameN`, `nameP` look for a name of the rank of a tape. They take a budget, a number that limits the search, and may give no answer. All use a finite list of further supported bases. `nameN` and `nameP` also use a list of *rules*: a rule is a supported base for some G with a table of names,
each entry naming an ordinal e and the next value of G above e [`RulesOk`]. `nameP` also uses a sequence A of blocks with epsilon numbers as ranks; from each a block for the next epsilon number is formed in a fixed way, and its tape has to be reached by calls from some T_n [`AtomsOk`].

- If one of the programs answers on a tape P, then P is valid and has a rank, and the answer is a name of it [`nameB_right`, `nameN_right`, `nameP_right`].
- Each program has a class of tapes on which it gives one and the same name of the rank at all large budgets; no such budget is computed [`nameB_answers`, `nameN_answers`, `nameP_answers`]. The three classes [`CompositeAt`, `CompositeN`, `CompositeP`] grow in this order and have the closure properties of the joint class. The first contains the tapes reached by calls from some T_n, the valid tapes whose rows after the
  second are all of the form (0,1,2,j,j+1) or (0,1,2,p,j,j+1)/3 with p ≥ 3, and blocks assembled as in appendix C. The second adds blocks continued by the base of a rule whose table reaches their rank, and some products and powers with them. The third adds products and powers of blocks with ranks in Cl(A), the closure of 0 and the ranks of A under addition and x ↦ ω^x.
- If `nameP` names two tapes over the same T and the same list of bases, possibly with different rules, sequences A and budgets, a program returns the order of the ranks from the names [`nameP_compared`].
- From a name of x and a sequence A as above, a program reaches a name of ω^x, the same one at all large budgets, exactly if x is in Cl(A) [`omega_power_named`].
- A class like the first, defined with the ε-jump (`CompositeInput`), has names over every supported base: each of its tapes has a rank with such a name [`composite_has_name`]. This theorem gives no program.

*Example:* let T be the base for the fixed points of a ↦ ε_a. The first 6 rows of the tape of C have rank ε₀. Followed by the rows of T they are the tape below, whose rank is the first fixed point ζ [`zetaStep_rank`]; `nameN`, with a suitable rule, returns the name "chain 0, cut 7, call 0, cut 7, call 0, call 0, call 0" [`zetaStep_is`].

```
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7) (3,4,7,8)(0,1,2,7,8,9)/3 (3,4,7,9,10)(0,1,2,7,10,11)/3      (10 rows)
```

**Least length along a chain.** For every v < ε_(ω^ω) with a normal term there is an explicit tape of rank ω^v. For every supported base and every n it is reached by calls from T_n [`least_reached`], and no tape of the same rank reached from T_n has fewer rows [`family_least`]. A tape of rank ε_f, f < ω^ω, with fewer rows than the shortest one of the recursive class is reached
from no T_n of any supported base [`short_outside`].

## F. To section 5: computing with names

**More operations.** Merging the parts of two names in non-increasing order gives the natural sum [`ord_nsum`]. From the left a name can be multiplied by ω and by a number n [`ord_wmul`, `ord_lmulN`] and divided by them, with remainder [`divW_unique`, `divN_unique`; n > 0]. Most of the operations on names also exist for tapes of `OrdK`; the results are the tapes of canonical names [`tapeC_canon`], not those of section 3.

**Names and notations.** In this part x is an ordinal below ε₀. mathlib writes these ordinals in Cantor normal form, as the type `NONote`. A program takes such a notation to the canonical name of the same ordinal [`ord_ofN`]. This is an isomorphism of orders [`noteIso`]. A program goes back: from a name it returns the notation of its ordinal, or the answer that the ordinal is at least ε₀ [`noteN_iff`, `noteN_none`, `noteIso_symm`]. For a tape of `OrdK` it returns the notation of the rank in the same way [`noteK_iff`, `noteK_none`].

**Rows and coefficients.** Write x in Cantor normal form, with a natural number as coefficient of each term and the exponents written in the same way. Let c be the largest coefficient, those inside the exponents included [`mc`]. Let h be the height: 0 for x = 0, otherwise one more than the height of the leading exponent [`hgt`].
A tape of rank x that is reached from the chain has at least c + 2, at least h + 2 and at least c + h + 1 rows [`coef_rows`]. For every number k > 0 a tape reached from the chain has rank k and k + 2 rows, and for ω, ω^ω, ω^(ω^ω), … there are such tapes with h + 2 = c + h + 1 rows [`coef_sharp`, `hgt_sharp`, `leastN_met`].
More precisely, for every rank below ε_(ω^ω) a program finds from the normal term the least number of rows of a tape of this rank reached from the chain, and such a tape with this number of rows [`rows_least`, `rows_met`].
The restriction to the chain is needed: for every k there is a tape of `OrdK` with k + 3 rows and the rank 2^k [`rows_out`]; for k ≥ 2 it is not reached from the chain [`out_cone`].

**The sequences.** Let x⟨i⟩ be member i of mathlib's sequence for the limit x, counted from 0. In mathlib ω^(b+1)⟨i⟩ = ω^b·(i+1), ω^b⟨i⟩ = ω^(b⟨i⟩) for a limit b, and in a sum only the last term changes. Then x[n] = x⟨2^(n+1) − 1 + s⟩ [`fs_note`].
The number s is found as follows [`shift`, `lateN`]. Let ω^a be the last term of x. Go from a to the exponent of its last term, from there again to the exponent of the last term, and so on. If one of the ordinals after a is T·ω with T one of 1, ω, ω^ω, …, then s = 1, otherwise s = 0. Some values, for the tapes reached from the chain:

| x | ω | ω^ω | ω^(ω^ω) | ω^(ω^ω + ω) | ω^(ω^(ω²)) | ω^(ω^(ω³)) |
|---|---|---|---|---|---|---|
| s | 0 | 0 | 1 | 0 | 1 | 0 |
| x[0] | 2 | ω² | ω^(ω³) | ω^(ω^ω + 2) | ω^(ω^(ω·3)) | ω^(ω^(ω²·2)) |

So (ω^a)[n] is not always ω^(a[n]) [`fs_www`]. The restriction to the chain matters: `S (0,1,2,3,4,5)/3 (0,1,2,4,5,6)/3 (0,1,2,5,6,7)/3` also has rank ω^(ω^ω), is not reached from the chain, and its call 0 has rank ω^(ω²). mathlib's sequences, too, have Bachmann's property [`mf_bach`].

**The functions.** For mathlib's g′_x the start is g′_0(n) = n+1; g′_(x+1)(n) is the result of applying g′_x to n, n times in a row, and g′_x(n) = g′_(x⟨n⟩)(n) for a limit x. For all n:

- g′_x(n+1) ≤ g_x(n) + 1 [`mathlib_le_fast`], with equality if x is finite [`fast_finite`];
- 2^(g_x(n)+1) ≤ g′_(1+x)(2^(n+1)) [`fast_le_mathlib`]; for x ≥ ω the index 1+x is x;
- g′_ω(2^(n+1) − 2) ≤ g_ω(n) for n ≥ 1 [`fast_omega_ge`]. So at ω an exponential change of the argument is needed in the second line.

**Runs.** Let a tape of rank x be reached from the chain, and let r be the end of the counter that starts at k and is raised by every step. Let m be the larger of k and the number of rows, and e the leading exponent of x.

| Rank | r is not small | r is not large | |
|---|---|---|---|
| x ≥ ω | h_x(k) ≤ r | r + 4 ≤ g_x(m²+3m+4) | [`run_chain_name`] |
| ω ≤ x < ε₀ | g′_e(k+1) ≤ r + 1 | r + 4 < g′_x(2^(m²+3m+5)) | [`run_mathlib`] |
| x = ω^a, ω ≤ a < ε₀ | g_a(k) ≤ r | 2^(r+4) ≤ g_a(2^(m²+3m+4)) | [`run_power`] |
| 0 < x < ε₀ | g_e(k) ≤ r | 2^(r+4) ≤ g_(3+e+1)(2^(m²+3m+4)) | [`run_log_all`] |

In the last line the index 3+e+1 is e+1 if e ≥ ω [`run_log_inf`]. For finite e it is not the best one: r ≤ g_(e+2)(4m) for e ≥ 1 [`run_index_all`], and g_(e+1)(k) ≤ r for e ≥ 2 [`run_index_low`]. If x = ω^e with e ≥ 1 finite, then six applications of g_(e+1) to m are enough as an upper bound [`run_index`]. The line has no unknown constant, because the coefficients of x are bounded by the rows as above. For tapes reached from other roots, that is, valid stable tapes with a rank for which rule 2 is never used, only the existence of an upper bound is proved [`run_upper_ex`].
