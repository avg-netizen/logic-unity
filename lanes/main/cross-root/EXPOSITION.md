# Ranks of tapes: two classes on which they are computed

State of 23 December 2026. The reader is assumed to know ordinals, normal functions and epsilon numbers, and nothing about this project.

A *tape* is a finite list of finite rows of numbers. A valid tape can have an ordinal, its *rank*, defined by a recursion that may be transfinite. Can the rank be computed from the tape?
The results below answer this for **two classes of tapes, not for all valid tapes**; section 6 says what is open.

Every result stated here as proved is proved in Lean 4 with mathlib (axioms: propext, Classical.choice, Quot.sound). Lean names stand in brackets; they are declared in `lean/LogicUnity/`, most of them in
the modules `CrossRepo/RoadCrossRoot….lean`, and forty of the main theorems are collected in `RoadCrossRootMain`. The examples were run with `lanes/main/agents-2026-12-23/tape-tool/tape.sh`;
the outputs are shortened. This program evaluates functions that are proved correct [`answer_means`]; its reading and printing of text is not covered by a proof.

## 1. Tapes and ranks

**Tapes.** The rows are numbered from 1. A row is a list of natural numbers together with a number, its *step*. We write `(0,1,2,3,4,5)/3` for a row with step 3, and leave the step out where the length
forces it. The notion is due to Qi ("Notes on Laver tables", arXiv 2501.06733, "basic Laver patterns"). A tape is **valid** if

- it begins with the rows `(0,1,2)(0,1,2,3)`, both with step 1;
- row i is strictly increasing, has at least three entries, and ends in i, i+1;
- the step fits the length: length 2l+1 has step l, length 4 has step 1, and an even length 2l > 4 has step l or l−1.

This is a test on the rows [`valid_iff_syntax`].

**Copying.** Let t be the last row, l its step, and a < b the entries of t at the places l+2 and l+1 from the end. *Copying* removes t and appends copies of the rows a, …, b−1 with renamed entries: an entry
x ≥ a is moved up by the difference between the last entry but one of t and a; an entry below the first entry of t stays; an entry between them must occur in t and is replaced by the entry of t that stands l places later. If this is not possible, the last row *cannot be copied*.

**Rank.** The first rule that applies gives the rank of P [`HasRankRaw`].

1. The tape with two rows has rank 0.
2. If the last row cannot be copied, take the rank of P without the last row.
3. If the last row begins with 0,1,2 and has five entries, take the rank of P without the last row, plus 1.
4. If the last row begins with 0,1,2 and has six entries and step 3, let a be its fourth entry. Remove the row and then repeat m times: append the row (a, n+1, n+2), where n is the present number of rows, and
   copy. Take the supremum over m ≥ 1 of the ranks of the resulting tapes.
5. Otherwise copy, then complete the rows of odd length greater than 3 (another operation of Qi, which can insert further rows), and take the rank of the result.

The tapes used on the right are the *calls* of P. A tape has at most one rank [`hasRankRaw_unique`]. We do not have a proof, without further assumptions, that every valid tape has one; so this is a hypothesis below where it is needed.

**Smallest examples.** Most tapes below begin with the three rows `(0,1,2)(0,1,2,3)(0,1,2,3,4)`, the *stem*, written `S` in the examples. In the program's notation `w` is ω and `e_x` is ε_x.

```
(0,1,2)(0,1,2,3)                       rank: 0         S (0,1,2,3,4,5)/3                   rank: w
S                                      rank: 1         S (0,1,2,3,4,5)/3 (0,1,2,5,6)       rank: w + 1
S (0,1,2,4,5)                          rank: 2         S (0,1,2,3,4,5)/3 (0,1,2,4,5,6)/3   rank: w^w
S (0,1,2,4,5)(3,5,6)                   rank: 4         (0,1,2)(0,1,2,3)(2,3,4)             rank: 0
                                                       (0,1,2)(0,1,2,3)(0,1,2,3,5)         valid: no
```

The tape of rank ω shows rule 4, with a = 3. Appending `(3,4,5)` to the stem and copying gives `S (0,1,2,4,5)`, of rank 2. Appending `(3,5,6)` to that and copying gives a tape of rank 4. The supremum over all m is ω.

**Two operations.** A tape is *stable* if completion inserts nothing at any of its rows, whatever rows are appended to it. A list D of rows is *isolated* if every row has only entries ≥ 3, or consists of 0,1,2 followed by entries ≥ 3 (with a
small condition on length and step). Let B be the tape with two rows.

- *Sum.* Let U be valid and stable with rank x, D isolated, and B followed by D valid with rank y. Then U followed by D, with the entries of D from 3 on moved up accordingly, has rank x + y [`add_isolated`].
- *ω-pointer.* Let D be isolated and not empty, and B followed by D valid and stable with rank x. Appending the row (0,1,2,3,n+1,n+2)/3, n the number of rows, gives rank x·ω [`omega_pointer_rank`].

## 2. The recursive class

**From trees to tapes.** The tapes of this class are the stem followed by a list U of rows, the *block*. Blocks are written by finite trees [`Tr`, `Sp`, `Wd`].

- A *leaf* is a block of one of a few basic kinds, whose rank is read directly.
- A *step* is a short pattern of rows that can be placed at any row number j. The *ε-step* is (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3; it leads from an epsilon number to the next one. Every other step has a number n and two trees as parameters, its *position* and its *coefficient*.
- A *word* is a step alone, a step followed by the block of another tree (a *letter*), two words after each other, or a word with closing rows of several kinds.
- A *row* takes a tree (its *base*), a step and a word and writes the block of the base, the word, and usually a closing row. The result is a tree again, so it can be a base, position, coefficient or letter in further trees.

A tree has a computed list of rows [`Tr.rows`] and, if certain conditions on sizes hold, a finite *description* [`Tr.desc`]. The **recursive class** consists of the tapes "stem and rows of a tree with a description" [`TreeIn`; `TreeBase` for the block].

**Descriptions.** A description is a finite term whose value, its *rank*, is an epsilon number [`Desc.rank`]. Let C be the supremum of the ordinals that occur in the least realizations of finite patterns with two relations in the sense of Carlson [`coreBound`]. We use only that
ε_C = C [`expr_fixed`] and ε_(ε₀) < C [`core_gap`]. A description has one of two forms:

- ε_f, where f < ε₀ is given by its Cantor normal form;
- ε_c, where c is a Cantor sum with exponents f or v + f, f < ε₀, v the value of an *expression*, and an expression in the first exponent. Expressions are C and `S_n(p, q, c)`, with expressions p, q and a sum c of the same kind, possibly empty.

The values of `S_n(p, q, c)` come from a hierarchy of Veblen type. Let F_0(a) = ε_a. Let F_(n+1) enumerate the fixed points z of F_n such that, for every position r < z, the Veblen function over F_n with coefficient z at position r also has the value z at 0.
Then `S_n(p, q, c)` is the c-th value above p, counted from 0, of the Veblen function over F_n with coefficient q at position p.

*Examples:* ε₀; ε₂, which is the block of ε₀ with two ε-steps; C; and a row whose base, position and coefficient are all C.

```
S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3                                            (6 rows)    rank: e_0
S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3
      (3,4,7,8)(0,1,2,7,8,9)/3 (3,4,9,10)(0,1,2,9,10,11)/3                            (10 rows)   rank: e_2
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3                        (8 rows)    rank: C
the same 8 rows, then (3,4,9,10)(0,1,2,9,10,11)/3 … (0,1,2,9,31,32)/3                 (31 rows)   rank: S_1(C, C, w)
```

**Decision, rank, comparison.** One program takes any list U of rows. It answers exactly if U is a block of the class [`class_decided`], and the answer is a description whose rank is the rank of the tape [`class_rank`]. Another returns a tree with a description and with the rows U, again
exactly on the class [`treeOf_spec`, `treeOf_iff`]. For two blocks of the class whose tapes have ranks x and y, a third returns the order of x and y [`class_compared`].

**Which ranks occur.** An ordinal is the rank of a tape of the class exactly if it is the rank of a description that is well formed and *attained* [`class_ranks`]. "Attained" is a condition on the term [`Att`]: ε_f with f < ε₀ is attained if f < ω^ω or f is a limit; in the second form certain expressions
with an empty sum are excluded. These are also exactly the descriptions of trees [`attained_iff`]. It follows that ε_(ω^ω) is a rank of the class and ε_(ω^ω+1) is not.

**Canonical tapes.** A program assigns a tape Q to P, exactly for P in the class [`canonical_total`]. Q is valid, in the class, and has the rank of P [`canonical_sound`]. For P, P′ in the class with ranks x, y, the canonical tapes are equal exactly if x = y [`canonical_unique`].

**Shortest tapes.** Another program also answers exactly on the class [`shortest_total`]. Its value is in the class and has the same rank [`shortest_sound`], and no tape **of the class** with this rank has fewer rows [`shortest_in_class`]. *Example:*

```
S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,5,6,7)(3,5,6,7,8)      (7 rows)   rank: e_0   shortest tape: the one with 6 rows above
the tape of C above                                         (8 rows)   rank: C     shortest tape: the tape itself; canonical tape: 13 rows
```

**Shorter tapes outside the class.** The words "of the class" are needed.

- For every m > 0 there is a valid stable tape of rank ε_(2m) with 2m+7 rows; the class needs 4m+6 [`half_nat`]. For every n there are f < ω^ω and a valid stable tape of rank ε_f with at least n rows fewer than the class needs [`gap_unbounded`].
- There is a valid stable tape of rank ε₀ with 5 rows; the class needs 6 [`seed_shorter`].
- A tape of rank ε_f, f < ω^ω, with fewer rows than the shortest tape of the class is not in the class [`short_not_class`]. This applies to the tapes just named [`half_not_class`, `seed_not_class`].

*Example:* in the second tape the last row stands for a copy of the two rows before it. Nothing here says that these tapes are the shortest of all.

```
S (0,1,2,4,5)(2,3,4,5,6)                                                    (5 rows)   recursive class: no   rank: e_0
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(3,4,7,8)(0,1,2,7,8,9)/3 (7,9,10)     (9 rows)   recursive class: no   rank: e_2
```

**Number of calls.** A version of the deciding program that stores intermediate results gives the same answers on every tape [`reader_same`]. On a list U of r rows it makes at most 9251·(r+1)^14 calls, whether U is in the class or not [`reader_calls`]; the work inside the reading of a leaf is not counted. For a version that
also stores results inside the leaves, with the same answers [`readD'_eq`], its calls, plus those of one leaf reading for each stored tape and block, are at most 508805·(r+3)^21 [`totalE_calls`]. **These bounds count calls. They are not bounds on running time.**

**Unique reading.** Different trees can write the same rows. The *amount* of a word, over a given description and step, is the sum of powers of ω that the word contributes to the rank; it need not exist.

- *Words.* Take two words that have amounts, each over its own description and step, and a row number j > 4. They write the same rows at j exactly if their computed canonical forms at j are equal [`words_unique`].
- *Trees.* A normal form is computed from the rows alone. It is the normal form of every tree with a description and these rows [`trees_unique`]. Two trees with descriptions have the same normal form exactly if they have the same rows [`trees_share_form`]. Every list of rows can be read back from its normal form [`normal_form_rows`].
- *Amounts.* Let D describe a block, let j > 4, and fix the step. Two words with the same rows at j that both have an amount have the same amount [`amount_unique`].
- *Markers.* In the same situation, let a word have a non-empty amount in the step k, and let K be a well-formed canonical word form with the same rows at j. Then k is the largest step of K, where steps are read with any pair of exact tests [`markers_forced`]; there is such a pair [`descT_exact`]. So the rows force the step.

**Needed constructors.** Words have eleven constructors. A set of them is *enough* if every tree with a description has the same rows as a tree with a description that uses, at every depth, only word constructors of the set. A set is enough exactly if it contains `put` (step with letter), `cat` (two words), `cap` (closing row over a word),
`ovr` (word with a small block over it), `hi` and `mk` (two kinds of pointer rows), and one of `one` (step alone) and `sm` (step with a small letter) [`constructors_needed`]. So `inn`, `ptr` and `nst` are never needed. This is an existence statement, without a program for the translation.

**A well-quasi-order.** Every rank of the class has a canonical tree. A block U *is covered by* a block V if the canonical tree for U embeds in that for V, in a sense like that of Kruskal's theorem [`cov`]. This is decidable.

- In every infinite sequence of blocks of the class some block is covered by a later one [`class_wqo`]. There is no bound for the two places.
- If U is covered by V and the tapes have ranks x and y, then x ≤ y [`cover_rank`].
- A finer decidable relation [`covF`] asks in addition for embeddings of the rows and of the normal forms. It has the same property for infinite sequences [`finer_wqo`]. It is reflexive exactly on the blocks of the class, transitive, and antisymmetric [`finer_order`].

*Example:* there is a tape with 49 rows and rank `S_1(C, C, w)`. It and the tape with 31 rows above cover each other, so `cov` is not antisymmetric. A tape with 57 rows has rank `e_(w^(S_1(C, C, w) + 1))`. The program says that the 49-row tape has the smaller rank and is covered by it, but not conversely.

## 3. The joint class

The recursive class has only epsilon numbers as ranks. The **joint class** [`OrdZ`] is the smallest class of tapes such that

- it contains the recursive class;
- it contains the valid tapes for which rule 5 is never used; their ranks are below ε₀ and are read by a program [`noteFor_domain`, `noteFor_sound`];
- it contains the tapes with an *assembled* block: these blocks are put together by fixed operations from basic ones, and their ranks are below ε_(ω^ω) [`Assembled`, `Assembled.bound`];
- it is closed under the sum and the ω-pointer of section 1, with the conditions "stable", "isolated" and "not empty" stated there;
- if P is valid, rule 2, 3 or 5 leads from P to Q, and Q is in the class, then P is in the class.

```
(0,1,2)(0,1,2,3)(2,3,4)                                                    class OrdZ: yes   rank: 0
S (2,3,4,5)                                                                class OrdZ: yes   rank: w^w
S (0,1,2,4,5)(2,3,4,5,6)                                                   class OrdZ: yes   rank: e_0
the 8 rows of C, then (0,1,2,9,10)(0,1,2,9,10,11)/3 (9,10,11,12)
      (9,10,11,12,13)(0,1,2,9,13,14)/3 (9,13,14,15)(9,13,14,15,16)         class OrdZ: yes   rank: C + w^(e_0*2)
```

**Decision and rank.** A search takes a number k and a tape P and answers with a term, with "no", or with "k is too small". If P is valid and has a rank, it answers with a term or "no" for all large k [`ordZ_search_ends`]; no bound for k is computed. For every P and k, a term means that P is in the class and has the value of the term as rank
[`ordZ_search_yes`], and "no" means that P is not in the class [`ordZ_search_no`].

**Comparison.** Two tapes of the class have ranks, and a program returns their order [`ordZ_compared`]. *Example:* the program finds the rank of C smaller than that of the last tape above.

**Which ranks occur.** Every ordinal below has at most one *normal term*: a sum of powers of ω in the usual order, where a summand is either the rank d of a well-formed description, or ω^e with a normal term e whose value is not an epsilon number. The *exponent* of a summand d is d itself. An ordinal is a rank of the joint class exactly if it has a
normal term in which every exponent is below ε_(ω^ω) or of the form d + n, with n a natural number and d the rank of a well-formed attained description [`ordZ_ranks`]. This is decided by reading the term [`inzB_iff`].

**Canonical tapes.** Every term of this kind has a tape, which is valid and has the value of the term as rank, whether or not this rank occurs in the class [`tapeZ_rank`]. For a normal term, the tape is in the class exactly if the condition on the exponents holds [`tapeZ_iff`]. The canonical tape of a tape P of the class is the tape of the normal term of its rank. It is in the
class [`canonZ_in`], has the same rank [`canonZ_rank`], and is its own canonical tape [`canonZ_idem`]. Two tapes of the class with ranks x and y have the same canonical tape exactly if x = y [`canonZ_iff`]. It need not be shortest: a tape of the class with rank 4 has 5 rows and its canonical tape 6 [`four_short`]; one with rank ω^ω has 4 rows and its canonical tape 5 [`power_short`].

**Arithmetic.** Let P and Q be in the class, with ranks x and y. Three programs return valid tapes of rank x + y, x·y and x^y, for all such pairs [`plusZ_rank`, `mulZ_rank`, `powZ_rank`]. A result that lies in the class is its own canonical tape [`ops_canon`].

- The sum is always in the class [`plusZ_in`].
- The product is in the class exactly if x·y is a rank of the class [`mulZ_iff`]. This holds exactly if x < ε_(ω^ω), or every exponent e in the normal term of y satisfies e < ω or a + e = e, with a the leading exponent of x [`mul_rank_iff`]. So it holds if x < ε_(ω^ω) [`mul_rank_low`], and if y < ω^ω [`mul_rank_fin`].
- The power is in the class exactly if x^y is a rank of the class, which is decided by a test on terms [`powZ_iff`]. If x, y < ε_(ω^ω), it is one [`pow_rank_low`]. If x ≥ ε_(ω^ω), it is one exactly if y = 0, y = 1, or y > x is the rank of a well-formed attained description [`pow_rank_big`]. So x·x is not a rank of the class for x ≥ ε_(ω^ω) [`square_out`].

*Example:* the canonical tape of C has 13 rows. The programs give 14 rows for C·ω, in the class; 23 rows for C·C and 15 rows for C^ω, both not in the class. (These numbers were computed with the Lean functions directly, not with `tape.sh`.)

## 4. A larger class, with names instead of terms

The *chain* of the ε-step is a sequence of tapes T_0, T_1, …: the stem, the block of C, and a group of rows that belongs to the function F_n of section 2. The supremum of their ranks is the *height* H. A **name** is a number n with a list of moves. A move cuts a tape after its first k rows, or passes to one of its calls. The
name denotes the rank of the tape that is reached from T_n by these moves [`denotesE`].

The class `OrdK` contains the joint class [`ordZ_in_ordK`], all tapes reached from some T_n by calls, and some further blocks made from described ones, and it has the same closure properties. Its ranks are below H [`OrdK.low`].

- A search with a number k answers yes, no, or "k is too small". On a valid tape with a rank it answers yes or no for all large k [`ordK_search_ends`]; no bound for k is computed. On every tape a yes and a no are right [`ordK_search_right`].
- Every tape of the class has a rank, and a program returns a name of it [`ordK_named`]. For two tapes of the class a program returns the order of the ranks [`ordK_compared`].

*Example:* the first 7 rows of the tape of C, and two tapes with 18 rows that differ in the last row only [`epsT_in`, `epsT_outside`, `innT_out`].

```
S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)   class OrdZ: no   class OrdK: yes   name of the rank: chain 0, cut 7
17 rows, then (0,1,2,16,18,19)/3                  class OrdZ: no   class OrdK: yes   name of the rank: chain 1, cut 16, call 0, cut 18, call 0, cut 18
the same 17 rows, then (0,1,2,17,18,19)/3         class OrdZ: no   class OrdK: no
```

## 5. Names at other bases

Let F be a normal function whose values are epsilon numbers, and let T assign a list of rows to each row number. **T is a supported base for F** if its rows satisfy a condition on their form and appending T to any non-empty block whose rank is an epsilon number z gives a block whose rank is the next value of F above z [`Jumps`]. (Here a block has rows of certain forms, its tape
is valid, stable and has a rank, and rule 2 never occurs in the computation.) The ε-step is a supported base for a ↦ ε_a [`epsilon_jump`]. From a supported base for F one constructs one for the function that enumerates the fixed points of F [`Jumps.derivative`]. Every supported base has its own chain and names.

Three programs `nameB`, `nameN`, `nameP` compute names over a supported base T, with a finite list of further supported bases. They take a budget and may give no answer. `nameN` also uses a list of *rules*, that is, supported bases with a sound table of names [`RulesOk`]. `nameP` also uses a table A of blocks with epsilon numbers as ranks, each of which, continued in a fixed way, is reached from a tape
of the chain of T [`AtomsOk`].

- If one of the programs answers on a tape P, then P is valid and has a rank, and the answer is a name of it [`nameB_right`, `nameN_right`, `nameP_right`].
- Each program has a class of tapes on which it gives one and the same name of the rank at all large budgets; no such budget is computed [`nameB_answers`, `nameN_answers`, `nameP_answers`]. The classes have the closure properties of section 3. They start from tapes read along the chain, valid tapes of a simple kind, and blocks of rank below ε_(ω^ω) made with the given bases [`CompositeAt`]; for `nameN` also from blocks continued by the step of a rule
  whose table covers the rank, and from certain products and powers with them [`CompositeN`]; for `nameP` also from products and powers of blocks with ranks in the closure of 0 and the ranks of A under addition and x ↦ ω^x [`CompositeP`].
- If `nameP` names two tapes over the same T and the same list of bases, possibly with different rules, tables and budgets, a program returns the order of the ranks from the names [`nameP_compared`].
- Given a name of x over T and a table A as above, a program settles at large budgets on a name of ω^x exactly if x is in the closure just described [`omega_power_named`].
- A class like that of `nameB`, defined over the ε-step (`CompositeInput`), has names over every supported base: each of its tapes has a rank with such a name [`composite_has_name`]. This theorem gives no program.

*Example:* let T be the base for the fixed points of a ↦ ε_a. The block of ε₀ followed by T has as rank the first fixed point ζ [`zetaStep_rank`], and `nameN`, with a suitable rule, returns the name "chain 0, cut 7, call 0, cut 7, call 0, call 0, call 0" [`zetaStep_is`].

**Least length along a chain.** For every normal term with value v < ε_(ω^ω) there is an explicit tape of rank ω^v. For every supported base and every n it is reached by calls from T_n [`least_reached`], and no tape of the same rank reached from T_n has fewer rows [`family_least`]. A tape of rank ε_f, f < ω^ω, that is shorter than the class allows is reached from no T_n [`short_outside`].

## 6. What is not known

The results cover the recursive class and the joint class, and in part the larger classes of sections 4 and 5. They do not cover all valid tapes.

- **The main question.** Is there a program that takes a tape alone, halts whenever the tape is valid with a rank below H, and returns a name of the rank? This is open.
- **Tapes without a rank.** No program here says that a tape has no rank. The searches of sections 3 and 4 are proved to end only on valid tapes with a rank.
- **Tapes outside the classes.** They exist already with four rows: for `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3` the program answers "no" for all three classes, and gives neither a rank nor a comparison.
- **The rest class `RestK`.** It consists of certain tapes that end with a row as in rule 4, over blocks taken from the chain. The last tape of section 4 is in it [`innT_rest`]; the rank of this tape is known [`innT_outside`]. No program is known that decides `RestK`.
- **The gap below C.** By [`class_ranks`] the ranks of the recursive class below C are of the form ε_f with f < ε₀, so no epsilon number from ε_(ε₀) on and below C is a rank of that class. Some of them are ranks of valid tapes, such as ζ [`zeta_rank`], but we have no tapes for all of them. It is also open whether every epsilon number between C and H is the rank of a block.
- **Running time.** For the recursive class there are bounds on calls, not on time. For the searches in the larger classes there is no bound.
- **Least length.** The least number of rows among *all* valid tapes of a given rank is not known, not even for ε₀. Known are the least number within the recursive class, and along the chains for the ranks ω^v with v < ε_(ω^ω).
