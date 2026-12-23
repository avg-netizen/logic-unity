# First reading of the main text (sections 1 to 7), appendices not opened

Written before any other file was read. Reader: knows ordinals, epsilon numbers, normal functions; does not know the project.

## 1. Worked out by hand

**(a) `(0,1,2)(0,1,2,3)(2,3,4)`, table: 0.** Rule 5 again and again. Last row (2,3,4): a=2, b=3, copy row 2 with shift 1: (0,1,3,4). Then (1,3,4)(1,3,4,5); (1,3,4)(3,4,5); (1,3,4)(1,4,5);
(1,3,4)(0,4,5)(0,4,5,6)(4,6,7); (1,3,4)(0,4,5)(0,4,5,6)(0,6,7)(0,6,7,8). A row (0,n,n+1) has a=0 and goes by rule 2; a row (0,n,n+1,n+2) leads to (n,n+1,n+2), then to (0,n+1,n+2), then it goes.
So (0,6,7,8), (0,6,7), (0,4,5,6), (0,4,5) go, then (1,3,4) gives (0,3,4)(0,3,4,5), which go. Rank 0. Agrees.

**(b) `S (0,1,2,4,5)(3,5,6)`, table: 4.** a=3, b=5, copy rows 3 and 4 with shift 2: (0,1,2,5,6)(0,1,2,6,7). Completing: middle 2, p=1, row 2 leads from 2 to 1; nothing is met. Four rows of rule 3 after B. Rank 4. Agrees.

**(c) `S (2,3,4,5)`, table: w^w.** Copy row 3 with shift 1: (0,1,3,4,5) with step 2 (2 is replaced by 3). Completing: middle 3, p=1, path 3, 2, 1, so t=(2), A=(0,1), M=(3): new rows (0,1,2,3,4,5)/3 and (0,1,2,3,4,5,6)/3.
The last one copies row 2: (3,4,5,6); this one copies row 4: (0,1,2,4,5,6)/3. That is the tape next to it in the table. By rule 4 its call 0 ends in (0,1,2,3,5,6)/3; that one has rank w^2 (its calls have ranks w·2, w·4, …); call 1 has w^4. Supremum w^w. Agrees.

**Fundamental sequence.** (w·2)[n] = w + 2^(n+1), by the rule for sums (condition holds: both parts are w). w^2 is not in the text; from the tape of (c) I get w^2[n] = w·2^(n+1), so w^2[0] = w·2.

**Hardy value.** h_(w·2)(0) = h_(w+2)(0) = h_(w+1)(1) = h_w(2) = 2 + 8 = 10; by the sum rule h_w(h_w(0)) = h_w(2) = 10. Agrees. h_(w^2)(0) = h_(w·2)(0) = 10.

## 2. Not understood

1. Section 2, composites. With "the rank is G(o + c)" I could not get the example with two ε-jumps. Base ε_0, so o = 1; two jumps have rank ε_2, so c = 1. But a jump "with a placed block of rank x has the amount x", and here nothing is placed.
   My guess: the last jump is a closing jump that is not part of the word, and "nothing placed" counts as 1, the rank of the stem. The text says neither.
2. Section 2, `F_n[p,q]`. Only "a hierarchy of Veblen type". What do p, q and n do? All I can use is that `S_n(p,q,c)` is some epsilon number above p.
3. Section 2, "the word 'attained'": the central theorem [`class_ranks`] says "exactly the attained ones", and the main text does not say what is excluded. The example (ε_(ω^ω) yes, ε_(ω^ω+1) no) gives no reason.
4. Section 4, "T_n has the rank: the first value of F_(n+1) above C": the function needs a position and a coefficient, which are not given.
5. Section 4, `OrdW`: "trees whose parts are such wider blocks", "with conditions on their ranks" - which?
6. Section 6 as a whole gives the direction only. "Supported" is not explained even roughly; "budget" is not explained.

## 3. Terms used before or without explanation

- "a program is not usable" (table, section 4): explained only several paragraphs later.
- "canonical tape of u" (section 5): canonical tapes were defined in sections 2 and 3 for tapes, not for names. I suppose: the tape that the moves of the name reach.
- "comes from the chain", "reached from the chain", "along the chains": the chain was defined as a sequence of tapes; only from section 5 one sees that "reached by calls" is meant, and in section 4 cuts are moves as well. Do cuts count or not?
- "budget" (section 6), "the class `RestK`" (section 7), "a block in the sense of appendix E" (section 7).
- "step": defined, but what it is for becomes clear only under "Copying".
- "further block" (section 4), "assembled block" (section 3): sent to the appendix. Acceptable for "assembled", since the effect on ranks is given; nothing is given for "further".

## 4. Where I would have had to look into an appendix

- Section 2, "Descriptions" and "Blocks" (B.1, B.2): needed to check any rank with C in it.
- Section 4, "the jump J_(n+1) of appendix B.2": needed for the definition of names, on which sections 4 and 5 rest.
- Section 4, "further blocks".

## 5. Read twice

- Introduction: it says what the question is and that there are limits, but not which results there are. After one page I did not know what is proved.
- Section 2, first paragraph on descriptions: "a finite sum c of powers of ω whose first exponent has the form v + f, where ... v is the value of an expression", with expressions defined only in the next sentence, and defined with c again.
- Section 2, "Blocks": two sentences with a list of five constructions each.
- Section 3, "The exponent of a summand d is d itself", and after it the condition on exponents.
- Section 4, the table: the cells hold half sentences ("the same", "right where it answers"); the text before it does not say in which order to read. The paragraph on names comes before one knows why names are needed.
- Section 4, "From a tape of `OrdW` to a tape of `OrdK` with the same rank no program is given" at the end of the point on ranks.
- Section 5, first paragraph: "defined on all canonical names ... work by search".
- Section 7, "Epsilon numbers that are not ranks of the recursive class": three theorems and one open question in one point.

## 6. Five sentences from memory

1. A tape is a finite list of rows of numbers, and a transfinite recursion with five rules gives some tapes an ordinal, its rank; whether every valid tape has one is not proved.
2. For a first class of tapes, written by finite trees, a program decides membership, returns the rank as a term over one constant C, compares ranks, and finds a canonical and a shortest tape within the class; all these ranks are epsilon numbers.
3. A second class, closed under sums, multiplication by ω and steps of the recursion backwards, has also ranks that are not epsilon numbers; its ranks are exactly described, and a search finds them, but it is proved to stop only on valid tapes that have a rank.
4. Larger classes are closed under products and powers, and two of them have as ranks exactly the ordinals below a certain countable ordinal H, each of which has a name: a starting tape and a list of moves.
5. On canonical names one can compare, add, subtract and take fundamental sequences, which satisfy Bachmann's property and give Hardy functions that increase and dominate each other as they should; a program that names every ranked tape below H is not known.

Sentences 1, 3 and 5 were easy. For 2 I could not say from the main text which epsilon numbers occur, and for 4 I had to go back twice to see which class has which property.
