# Ranks of tapes: classes on which they are computed

State of 23 December 2026. The reader is assumed to know ordinals, normal functions, the Veblen hierarchy and epsilon numbers, and nothing about this project.

A *tape* is a finite list of finite rows of numbers. A valid tape can have an ordinal, its *rank*, defined by a recursion that may be transfinite. Can the rank be computed from the tape?
The results below answer this for **some classes of tapes, not for all valid tapes**; section 7 says what is not known.

Every result stated here as proved is proved in Lean 4 with mathlib (axioms: propext, Classical.choice, Quot.sound). Lean names stand in square brackets; they are declared in `lean/LogicUnity/`, most of them in
the modules `CrossRepo/RoadCrossRoot….lean`. Fifty-two main theorems are collected in `RoadCrossRootMain`; the guide to the modules is [`README.md`](README.md). The examples were run with
`lanes/main/agents-2026-12-23/tape-tool/tape.sh`, and the outputs are shortened. This program evaluates functions that are proved correct [`answer_means`]; its reading and printing of text is not covered by a proof.

**How to read this.** Sections 1 to 7 are the main text. The appendices A to E, for sections 1, 2, 3, 4 and 6, hold the long definitions, the tables and further results. Lean names that begin with `Plain.` belong to definitions that repeat this text as worded; theorems show that they agree with the library.

## 1. Tapes and ranks

**Tapes.** The rows are numbered from 1. A row is a strictly increasing list of natural numbers together with a number, its *step*. We write `(0,1,2,3,4,5)/3` for a row with step 3, and leave the step out where the length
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

**Completing.** This is done to a row i of odd length 2l+1 > 3, and can insert further rows before it. Let p be the entry before the middle entry of row i. Start with the middle entry, and go from a number x to the third entry from the end of row x,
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
A tape has at most one rank [`hasRankRaw_unique`]. That every valid tape has one is proved here only under further assumptions; so it is a hypothesis below where it is needed.

The module `RoadCrossRootPlain` repeats these definitions line by line, and its rank is that of the library on every valid tape [`Plain.plainRank_iff`]; more on this, and an example for rule 5, in appendix A.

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
- *ω-pointer.* Let D be isolated and not empty, and B followed by D valid and stable with rank x. Appending the row (0,1,2,3,n+1,n+2)/3, n the number of rows, gives rank x·ω [`omega_pointer_rank`].

## 2. The recursive class

The tapes of this class are the stem followed by a list U of rows, the *block* of the tape. The rank of a block is the rank of its tape. The blocks are written by finite trees, and the ranks are described by finite terms.

**Descriptions.** The ranks of these tapes are written as finite terms over one constant C, a countable ordinal that comes from Carlson's patterns of resemblance. A *description* is ε_f with f < ε₀, or ε_c with a finite sum c of powers of ω whose first exponent has the form v + f, where f < ε₀ and v is the value of an *expression*.
Expressions are C itself and the terms `S_n(p, q, c)`, with expressions p and q: the c-th value above p of a function F_n[p,q], which belongs to a hierarchy of Veblen type over the function a ↦ ε_a. The *rank* of a description is its value, always an epsilon number. A condition, *well formed*, excludes double notations: two well-formed descriptions with the same rank are equal [`Desc.unique`]. Appendix B.1 has the full definitions, and B.10 that of C.

**Blocks.** A *jump* is a pattern of rows with a normal function G; put after a block whose rank is an epsilon number, it leads to the next value of G. The simplest one is the *ε-jump* (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3 at row number j, with a ↦ ε_a: it leads from an epsilon number to the next one. Every other jump used in this class has a number n and two suitable blocks, its *position* and its *coefficient*. If these have the ranks p and q, its function is F_n[p,q].

The blocks of the class are written by finite *trees*. A tree is a *leaf*, that is a block that is read directly, or it is composed of a smaller tree, the *base*, and rows after it. Mostly these rows form a *word*: jumps, blocks that are placed after them, and rows that point back to earlier places. A word has an *amount*, an ordinal: a jump with a placed block of rank x has the amount x; two words after each other have the sum of their amounts; a row that points back to the beginning of a word multiplies its amount by ω. If the base has the rank z, the word the amount c and the jump the function G, then the rank is G(o + c), where o is the least ordinal with G(o) > z.
Not every tree has a description; the conditions, the three kinds of leaves, and tables with the rows and the amount of every constructor are in appendix B.

The **recursive class** consists of the tapes "stem and rows of a tree with a description" [`TreeIn`; `TreeBase` for the block, `Plain.block_iff`].

*Examples:* ε₀; the same with two ε-jumps; C; a composite whose base, position and coefficient are all C.

```
S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3                                            (6 rows)    rank: e_0
S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3
      (3,4,7,8)(0,1,2,7,8,9)/3 (3,4,9,10)(0,1,2,9,10,11)/3                            (10 rows)   rank: e_2
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3                        (8 rows)    rank: C
the same 8 rows, then (3,4,9,10)(0,1,2,9,10,11)/3 … (0,1,2,9,31,32)/3                 (31 rows)   rank: S_1(C, C, w)
```

**Decision, rank, comparison.** One program takes any list U of rows. It answers exactly if U is a block of the class [`class_decided`], and the answer is a description whose rank is the rank of the tape [`class_rank`; for the rank of section 1, `Plain.class_answer`]. Another
returns the order of the ranks of two blocks of the class [`class_compared`]. A third, `treeB`, answers exactly on the class with a tree that has the rows U and the description found by the first program [`tree_of_tape`].

**Which ranks occur.** An ordinal is the rank of a tape of the class exactly if it is the rank of a description that is well formed and *attained* [`class_ranks`]; these are also exactly the descriptions of trees [`attained_iff`]. "Attained" is a condition on the term [`Att`], stated in appendix B.7.

For example, ε_(ω^ω) is a rank of the class, and ε_(ω^ω+1) is not. C is one, and ε_(C+1) is not, although the 8 rows of C followed by an ε-jump are a valid tape with this rank.

**Canonical tapes.** For each description there is one tree computed from it. Its tape is the *canonical tape* of every tape P of the class with this description. The program for it answers exactly on the class [`canonical_total`]. The canonical tape is valid, in the class, and has the rank of P [`canonical_sound`]. Two tapes of the class
have the same canonical tape exactly if they have the same rank [`canonical_unique`].

**Shortest tapes.** Another program, too, answers exactly on the class [`shortest_total`]. Its value is in the class and has the same rank [`shortest_sound`], and no tape **of the class** with this rank has fewer rows [`shortest_in_class`].

```
S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,5,6,7)(3,5,6,7,8)      (7 rows)   rank: e_0   shortest tape: the one with 6 rows above
the tape of C above                                         (8 rows)   rank: C     shortest tape: the tape itself; canonical tape: 13 rows
```

The words "of the class" are needed: ε₀ is also the rank of a valid stable tape with 5 rows outside the class [`seed_shorter`], and for other ranks the difference has no bound [`shorter_outside`; appendix B.8].

Appendix B contains more on this class: a bound for the number of calls that the program makes, which is polynomial in the number of rows; when two trees or two words write the same rows; which constructors are needed; and a well-quasi-order on the blocks that respects the ranks.

## 3. The joint class

The recursive class has only epsilon numbers as ranks. The **joint class** [`OrdZ`] is the smallest class of tapes such that

- it contains the recursive class;
- it contains the valid tapes for which rule 5 is never used, at any depth of the recursion; their ranks are below ε₀ and are read by a program [`noteFor_domain`, `noteFor_sound`];
- it contains the tapes with an *assembled* block, defined in appendix C; their ranks are below ε_(ω^ω) [`Assembled.bound`];
- it is closed under the sum and the ω-pointer of section 1, with the conditions "stable", "isolated" and "not empty" stated there;
- if P is valid, rule 2, 3 or 5 leads from P to Q, and Q is in the class, then P is in the class.

Assembled blocks are built from two kinds of simple blocks by appending rows. From blocks with the ranks x and y one gets blocks with the ranks x·y, x^y, x^x and the limit of x, x^x, x^(x^x), …; and from ε_a and y < ω^ω one with the rank ε_(a+y).

**Terms and ranks.** A *normal term* is a sum of powers of ω in the usual order, in which a summand is either the rank d of a well-formed description, or ω^e with a normal term e whose value is not an epsilon number. Every ordinal is the value of at most one normal term. The *exponent* of a summand d is d itself, since ω^d = d.
An ordinal is a rank of the joint class exactly if it has a normal term in which every exponent of a summand is below ε_(ω^ω) or of the form d + n, with n a natural number and d the rank of a well-formed attained description [`ordZ_ranks`]. This is decided by reading the term [`inzB_iff`].

**Decision and rank.** A search takes a number k and a tape P and answers with a term, with "no", or with "k is too small". For every P and k, a term means that P is in the class and has the value of the term as rank [`ordZ_search_yes`], and "no" means that P is not in the class [`ordZ_search_no`]. If P is valid and has a rank,
the answer is a term or "no" for all large k [`ordZ_search_ends`]; no bound for k is computed. Two tapes of the class have ranks, and a program returns their order [`ordZ_compared`].

**In the terms of section 1:** if P is in the class, the search gives one and the same term for all large k, and the value of this term is the only rank of P in the sense of section 1 [`Plain.joint_answer`]. For every tape and every k, an answer "term" or "no" is right [`Plain.joint_right`].

```
(0,1,2)(0,1,2,3)(2,3,4)                                                    class OrdZ: yes   rank: 0
S (0,1,2,4,5)(2,3,4,5,6)                                                   class OrdZ: yes   rank: e_0
the 8 rows of C, then (0,1,2,9,10)(0,1,2,9,10,11)/3 (9,10,11,12)
      (9,10,11,12,13)(0,1,2,9,13,14)/3 (9,13,14,15)(9,13,14,15,16)         class OrdZ: yes   rank: C + w^(e_0*2)
```

**Canonical tapes.** Every tape of the class has a canonical tape. It is in the class [`canonZ_in`] and has the same rank [`canonZ_rank`], and two tapes of the class have the same canonical tape exactly if they have the same rank [`canonZ_iff`]. It need not be the shortest one (appendix C).

**Arithmetic.** Let P and Q be in the class, with ranks x and y. Three programs return valid tapes of rank x + y, x·y and x^y, for all such pairs [`plusZ_rank`, `mulZ_rank`, `powZ_rank`]. A result that lies in the class is its own canonical tape [`ops_canon`].

The sum is always in the class [`plusZ_in`]. The product and the power are in the class exactly if x·y and x^y are ranks of the class, which a test on terms decides [`mulZ_iff`, `powZ_iff`]. They need not be: C·C is not such a rank [`square_out`]. The exact conditions are in appendix C.

## 4. Larger classes

Four more classes, `OrdP`, `OrdW`, `OrdK` and `OrdC`, are defined like the joint class. They have the same closure properties (the last two points of the definition), and they contain the tapes for which rule 5 is never used. They differ in their blocks, and `OrdK` and `OrdC` have some further tapes. For these two we need names for ordinals.

Let T_n be the 8 rows of C, followed by the jump J_(n+1) of appendix B.2 at row 9; these are 16 + 6n rows. The rank of T_n is the first value of the function F_(n+1) of appendix B.1 above C [`Plain.T_first`]. The sequence T_0, T_1, … is the *chain* of the ε-jump, and the supremum of the ranks is its *height* H [`Plain.H_lub`]. A **name** is a number n with a list of moves. A move *cut k* keeps the first k rows of a tape, where k is at least 2 and less than the number of rows,
and a move *call i* passes to its call i. The name denotes the rank of the tape that is reached from T_n by these moves [`denotesE`, `Plain.names_eq`]. The ordinals that have a name are exactly those below H [`named_iff`, `Plain.names_iff`]; this is an existence statement.

An ordinal below H can have several names; a program computes from any of them a *canonical* one [`canN`], and each ordinal below H has exactly one canonical name [`canon_all`].

**All classes at a glance.** "Decided" and "compared" mean by a program that is proved correct. "On ranked tapes" means: on valid tapes that have a rank the search ends with yes or no; on every tape an answer is right; no bound for the search is known.

| Class | Its blocks | Ranks | Ranks closed under x+y, x·y, x^y | Membership | Order of two ranks |
|---|---|---|---|---|---|
| recursive | those of trees with a description | the attained descriptions, all of them epsilon numbers | no | decided on every tape | compared |
| joint, `OrdZ` | recursive and assembled | normal terms whose exponents are below ε_(ω^ω) or of the form d + n | x+y yes, the others no | decided on ranked tapes | compared by terms |
| `OrdP` | those of `OrdZ`, and x·y, x^y, x^x of its blocks | normal terms with attained descriptions only | yes, by programs | decided on ranked tapes | compared by terms |
| `OrdW` | those of `OrdP`, and trees whose parts are such wider blocks | normal terms over a wider set of epsilon numbers | yes, by programs | decidable on ranked tapes, but by a program that is not usable | the same |
| `OrdK` | those of `OrdZ` and further ones; also all tapes reached from the chain | all ordinals below H | yes; x+y by a program | decided on ranked tapes | compared by names |
| `OrdC` | those of `OrdK` and some of the chain, and x·y, x^y, x^x of its blocks; also all tapes reached from the chain | all ordinals below H | yes, without a program for tapes of `OrdC` | decided on ranked tapes | right where it answers; not proved to answer for all pairs |

**A class closed under products and powers.** The class `OrdP` is defined like the joint class, with one change: its blocks are all those formed from blocks of the recursive class and assembled blocks by the operations for x·y, x^y and x^x, where the block for x is not empty in the last two [`OrdP`, `BlkM`]. It contains the joint class [`OrdZ.toP`].

Its ranks are the smallest set that contains 0, ω and the ranks of the well-formed attained descriptions and is closed under x + y and x^y [`rankP_least`], and programs return tapes of `OrdP` for sum, product and power without any condition [`sumP_spec`, `mulP_spec`, `powrP_spec`].

**Wider letters.** In the class `OrdW` the trees themselves are more general. The bases, the positions and coefficients of the jumps, and the blocks placed in words can again be blocks of this wider kind, with conditions on their ranks; for instance a block of rank C·C can be placed after a jump. All blocks of `OrdP` belong to them, so `OrdW` contains `OrdP` [`ordP_ordW`].
Its ranks are described exactly by terms [`ordW_ranks`] and as a least set [`rankW_least`]. It is closed under sum, product and power without conditions [`addW_spec`, `timW_spec`, `powW_spec`], and its tapes have canonical tapes [`canonW_iff`]. **The programs for this class search through all trees below a bound. They show that the questions are decidable, but they cannot be used, and they were not run.**

**Classes with names.** The class `OrdK` is defined like the joint class, with two additions: it contains all tapes reached from some T_n by calls, and the tapes with a *further block*. It contains the joint class [`ordZ_in_ordK`]. The ranks of its tapes are exactly the ordinals below H [`ordK_ranks`]. The class `OrdC` contains both `OrdK` and `OrdP` [`OrdK.toC`, `OrdP.toC`], and its ranks are those of `OrdK` [`ordC_ranks`]. The further blocks and the blocks of `OrdC` are defined in appendix D.

In all three classes every tape has exactly one rank in the sense of section 1. For `OrdP` a program gives a term for it [`Plain.classP_answer`], for `OrdK` a name [`Plain.classK_answer`], and for `OrdC` it is below H [`Plain.classC_rank`]. The precise statements are in appendix D.

**Which class contains which.**

- The recursive class is contained in `OrdZ`, and `OrdZ` in `OrdP` and in `OrdK` [`OrdZ.toP`, `ordZ_in_ordK`]. `OrdP` is contained in `OrdW` and in `OrdC`, and `OrdK` in `OrdC`.
- The ranks of `OrdP` are below H too [`rankP_height`], but neither of the classes `OrdP` and `OrdK` contains the other [`ordP_ordK`].
- `OrdC` is larger than `OrdP` and `OrdK` together [`newT_spec`]. Neither of `OrdW` and `OrdC` contains the other, and neither of `OrdW` and `OrdK` [`ordW_ordC`].
- For the ranks the picture is simpler: they form a chain. The ranks of `OrdZ` are ranks of `OrdP`, these are ranks of `OrdW`, and these are ranks of `OrdK`. Every step is strict [`ordZ_lt_ordP`, `rank_chain`]. `OrdK` and `OrdC` have all ordinals below H. From a tape of `OrdW` to a tape of `OrdK` with the same rank no program is given.

*Example:* the first 7 rows of the tape of C, and two tapes with 18 rows that differ in the last row only [`epsT_in`, `epsT_outside`, `innT_out`]. The first name says: the first 7 rows of T_0.

```
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)   class OrdZ: no   class OrdK: yes   name of the rank: chain 0, cut 7
17 rows, then (0,1,2,16,18,19)/3                  class OrdZ: no   class OrdK: yes   name of the rank: chain 1, cut 16, call 0, cut 18, call 0, cut 18
the same 17 rows, then (0,1,2,17,18,19)/3         class OrdZ: no   class OrdK: no
```

## 5. Computing with names

By section 4 the canonical names stand one to one for the ordinals below H, in the same order [`ordIso`], and the order is decided. The following programs are defined on all canonical names. They work by search; no bound for their running time is known, and they can be slow already at the rank of a tape with 15 rows.

**Arithmetic.** There are programs for x + y, x·n and x·ω [`ord_add`, `ord_nsmul`, `ord_mulW`], for the difference that solves y + z = x if y ≤ x [`ord_sub`, `sub_unique`], and for the question whether x is zero, a successor or a limit [`kindC_spec`]. Every name is split into its *parts*: the powers of ω, in non-increasing order, whose sum it is [`parts_unique`].
Adding the lists of parts gives the natural sum [`ord_nsum`]. From the left a name can be multiplied by ω and by a number n [`ord_wmul`, `ord_lmulN`] and divided by them, with remainder [`divW_unique`, `divN_unique`]. Most of these operations also exist for tapes of `OrdK`; the results are the tapes of canonical names [`tapeC_canon`], which is another choice of canonical tapes than in section 3. For products and powers in general there is no program on names.

**Fundamental sequences.** If a tape falls under rule 4, its rank is the supremum of the ranks of its calls. So the calls give a sequence for a limit ordinal. For the canonical name u of a limit ordinal, take the canonical tape of u and apply rules 2 and 5 until rule 4 applies; u[n] is the canonical name for the rank of call n of the tape so reached [`fs`]. For the others let (u+1)[n] = u and 0[n] = 0.

- For a limit u the names u[0], u[1], … increase strictly, and their supremum is u [`fs_strict`, `fs_lub`].
- The choice of the tape does not matter as long as it comes from the chain: every tape of the same rank that falls under rule 4 and is reached from some T_m by calls gives the same sequence [`fs_any`]. Other tapes can give other sequences, already for ω [`two_seqs`].
- *Bachmann's property:* if u[n] < v < u, then u[n] ≤ v[m] for every m [`bachmann`].
- Let v be a limit, and let no part of u be smaller than the first part of v. Then (u + v)[n] = u + v[n] [`fs_add`]. Without the condition this can fail [`fs_add_fails`].

*Examples:* ω[n] = 2^(n+1) [`fs_omega`] and (ω^ω)[n] = ω^(2^(n+1)) [`fs_omW`]. No formula is given for the sequences of epsilon numbers.

**Hardy functions.** These sequences define functions on the natural numbers: h_0(n) = n, h_(x+1)(n) = h_x(n+1), and h_x(n) = h_(x[n])(n) for a limit x [`hardy`]. Each is computed by a program from the name of x. Every h_x is strictly increasing [`hardy_strict`], and if v < u, then h_v(n) < h_u(n) for all n from some number on [`hardy_lt`]; this number is not computed.
For example h_ω(n) = n + 2^(n+1) [`hardy_omega`], and h_(u+v) is h_u after h_v under the condition for sums above [`hardy_add`]. The same two statements hold for the fast-growing functions [`fast_strict`, `fast_lt`]. Nothing is claimed about the theories in which these functions are provably total.

## 6. Names at other bases

The ε-jump can be replaced by other patterns of rows. A *supported base* is, roughly, such a pattern T for a normal function F whose values are epsilon numbers; put after a block whose rank is an epsilon number, it leads to the next value of F. The ε-jump is one, for a ↦ ε_a. From a supported base for F one constructs one for the function that enumerates the fixed points of F [`Jumps.derivative`]. Each has its own chain and its own names.

Three programs look for names over such bases. If one of them answers on a tape, then the tape is valid and has a rank, and the answer is a name of it [`nameB_right`, `nameN_right`, `nameP_right`]. Each has a class of tapes on which it gives one and the same name at all large budgets [`nameB_answers`, `nameN_answers`, `nameP_answers`]. For example, one of them names a tape with 10 rows whose rank is the first fixed point of a ↦ ε_a. Definitions, classes and examples are in appendix E.

## 7. What is not known

"Open" and "not known" refer to this project, not to the literature.

- **The main question.** It is open whether there is a program that takes a tape alone, halts whenever the tape is valid with a rank below H, and then returns a name of the rank.
- **Tapes without a rank.** Whether there are valid tapes without a rank is not settled here, and no program here says of a tape that it has none. The searches of sections 3 and 4 are proved to end only on valid tapes with a rank.
- **Tapes outside the classes.** They exist already with four rows: for `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3` the program answers "no" for the recursive class, `OrdZ`, `OrdK` and `OrdP`, and gives neither a rank nor a comparison.
- **`OrdC` and `OrdW`.** There is no proof that the comparison for `OrdC` answers for every pair of tapes, and no program that names every tape of `OrdC`. For `OrdW` there is no usable program. No class that contains both is studied here.
- **The class `RestK`** of certain tapes that end with a row as in rule 4. The last tape of section 4 is in it [`innT_rest`], and the rank of this tape is known [`innT_outside`]. No program is known that decides `RestK`.
- **Epsilon numbers that are not ranks of the recursive class.** By [`class_ranks`] the ranks of this class below C are of the form ε_f with f < ε₀, so no epsilon number from ε_(ε₀) on and below C is one. By [`named_iff`] all of them are ranks of valid tapes, but that theorem does not produce the tapes; for the first fixed point of a ↦ ε_a we have one [`zeta_rank`]. It is open whether every epsilon number between C and H is the rank of a block in the sense of appendix E.
- **Running time.** For the recursive class there are bounds on calls, not on time. For the searches in the larger classes there is no bound.
- **Least length.** The least number of rows among *all* valid tapes of a given rank is not known, not even for ε₀. It is known within the recursive class, and along the chains for the ranks ω^v with v < ε_(ω^ω).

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

**Jumps.** A *jump* is a pattern of rows that can stand at any row number j > 3. (In the modules, and in older notes, it is called a step; this has nothing to do with the step of a row.) The *ε-jump* J_0 is (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3; it leads from an epsilon number to the next one [`epsilon_jump`].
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

**Written blocks** [`Plain.Written`]. For each n there are the written blocks *of level n*. They are the blocks that these rules give:

- The block of C, that is the 8 rows of C without the stem, is written, of every level.
- A written block of level n+1 is also one of level n.
- Let P and Q be written blocks of level n. Then P, followed by the jump with the number n, the position P and the coefficient Q, and by any list of items, is a written block of level n. An *item* is either this same jump again with a written block of level n placed over its start, or one row that points to the start of an earlier item.

An older program, `describe`, computes the descriptions of the written blocks of level 0, and it answers on no other blocks [`Plain.written_iff`].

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
With p and q the ranks of P and Q, the rank of the new block is the least value of F_0[p,q] above p [`Plain.computed_rank`]. The one for P = Q = C has 28 rows, and `describe` does not read it.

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

**Which ranks occur.** By section 2 the ranks of the class are the ranks of the attained descriptions. "Attained" means:

- ε_f with f < ε₀ is attained if f < ω^ω or f is a limit;
- ε_c of the second form is attained if, for every part `S_n(p, q, c′)` of it with an empty sum c′, no exponent f < ε₀ stands alone in a sum inside p or q.

It follows that ε_(ω^ω) is a rank of the class, and that ε_(ω^ω+1) and ε_(C+1) are not. But the 8 rows of C followed by an ε-jump are a valid tape of rank ε_(C+1). (These consequences are checked in Lean outside the library, in `Gap5.lean` and `Extra.lean` in the `scratch` folders of `agents-2026-12-23/exposition` and `exposition-review`.)

### B.8 Shorter tapes outside the class

The words "of the class" are needed. The following tapes are outside the class [`half_not_class`, `seed_not_class`], and nothing here says that they are the shortest of all.

- For every m > 0 there is a valid stable tape of rank ε_(2m) with 2m+7 rows, while every tape of the class with this rank has at least 4m+6 [`half_nat`, `shorter_outside`]. So the difference has no bound.
- There is a valid stable tape of rank ε₀ with 5 rows; the class needs 6 [`seed_shorter`].

```
S (0,1,2,4,5)(2,3,4,5,6)                                                    (5 rows)   recursive class: no   rank: e_0
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(3,4,7,8)(0,1,2,7,8,9)/3 (7,9,10)     (9 rows)   recursive class: no   rank: e_2
```

### B.9 Trees, words and rows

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

**The constant C.** It comes from Carlson's patterns of resemblance of order two and is defined without tapes. Two relations between ordinals a ≤ b are defined by recursion on b [`R1`, `R2`]. *a ≤₁ b* means: for every finite set F of ordinals below b there is a map from F to the ordinals below a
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

**Further blocks** [`Plain.Further`]. Two kinds are basic: the blocks of the recursive class with a rank ε_f, f < ε₀; and the blocks U for which every row has the form (0,1,2,p,j,j+1)/3 with p ≥ 3 and the tape "stem and U" is valid and has a rank. From further blocks the operations of the table in appendix C form further blocks, with the ranks given there; in the last line y < ε₀ is allowed now. There is one more operation:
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

**More on `OrdW`.** The blocks are described by the trees `Bl` with their words `Ww`, and `WideT` says that a list of rows is written by such a tree with a rank. The epsilon numbers among the ranks are no longer only those of attained descriptions: for a sum c of powers ω^e, where every e is itself a rank of the class and is below ε₀ or at least C, ε_c is a rank too [`rankW_least`].
Some restriction on the exponents is needed: ε₀ is a rank of `OrdW`, and ε_(ε₀) is not [`not_eps_closed`]. Three tapes separate the classes: one with 12 rows is in `OrdW` and not in `OrdC` [`stubP_out`]; one with 18 rows and the rank ε_(ω^(C·2)) is in `OrdW` and not in `OrdC`, and its rank is no rank of `OrdP` [`wideP_out`]; and one of the chain is in `OrdK` and not in `OrdW`, nor is its rank a rank of `OrdW` [`selfT_outW`, `zr_outW`].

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
