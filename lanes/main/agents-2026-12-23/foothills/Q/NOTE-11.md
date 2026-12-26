# Region Q, eleventh climb: a kind without limit above a kind with a limit, by program

General copying system, one row of letters, changed at the end only. Kind i is the jump i + 1; a list gives the limits of kinds 1, 2, …; n = none. No tapes. **Nothing here is proved; everything is [tested] on short words.**

## 1. Verdict

* **(0, n), (1, n) and (0, n, 1) have a translation of words into words without limits**, by recursion on the word. For (0, n) and (0, n, 1) it goes child by child from the start; for (1, n) too, after one simplification.
* **`join` is local after all.** My expectation in NOTE-8 (points of the next kind in one row join, so no local rule) was wrong. The points are translated one by one; the joining is done by the order of the words without limits.
* The same rules, put together, give one program for **every list of 0, 1 and none**: `rows/alllists.py`. It passes for all lists of 2, 3 and 4 kinds (section 4). This is the least certain part: four versions failed before it, and it was tested on words of at most 4 to 6 letters.
* No obstruction was found. The pair that I first took for one is in section 5.

## 2. The test

T is the candidate. For each word w: (down) each call of w has a T smaller than T(w); (left out) each call of T(w) without limits is at most T of some call of w. If both hold for all words and all numbers of copies, w and T(w) have the same rank; this is the argument of `RoadFootLimitTop.rank_o`. It is sharper than the tests of NOTE-7, which only compare tested words. Program `rows/totest.py`: 6 calls of w, 3 calls of T(w) (random words: 5 and 2).

## 3. The small lists

W = 1(∅). S = what stands before the last point. Target: kinds 0 and 1 without limit. o = contents of a point of kind 0, and whole words.

**(0, n)**, `rows/noneafter.py`. t1, t2 = contents of a point of kind 1, 2; s = contents of a 2 in a 2; t2 X = W · s X.

| last point | o | t1 | s |
|---|---|---|---|
| 0(X) | o S · 0(o X) | t1 S · 0(o X) | s S · 0(o X) |
| 1(X) | o S · 1(t1 X) | t1 S · 0(o(S 1(X))) | s S · 0(o(S 1(X))) |
| 2(X) | o S · 1(t2 X) | t1 S · 0(o(S 2(X))) | s S · 1(s X) |

**(1, n)**, `rows/onelocal.py`. Kinds 0 and 1 as in NOTE-9. t2 begins with 1(W); a 2(X) in it goes to 1(W p(X)). A leaf of kind 1 inside X lands in the row T 2(X) outside. So the closed number is 0(o(T 2(X))), and that is where the row outside comes in. But of these numbers only the last one counts: if a point of kind 1 stands behind the last 2 of X, the entry is 1(W p0(X) 0(o(T 2(X)))), p0(X) = p(X) up to the last 2. This is computed where T 2(X) is read, so the recursion is child by child, with finitely many readings. It agrees with the version that carries the row outside (`rows/onenone.py`) on all 62,040 words of at most 7 letters.

**Limits 0 and 1 in any order, then n**: the same, `rows/belownone.py`. **Limits 0 anywhere, 1 only above the last n**, for example (0, n, 1): `rows/blocks.py`, one more kind without limit for each n.

## 4. Tests

All with 0 "not down" and 0 "left out".

| program | lists | words | file (`rows/results/`) |
|---|---|---|---|
| noneafter.py | (0,n) | all 62,039 of <= 7 letters | smallnone.txt |
| onelocal.py | (1,n) | all 62,039 of <= 7 | smallnone.txt |
| belownone.py | (1,0,n), (0,1,n), (1,1,n) | all 26,606 of <= 6 each | smallnone.txt |
| belownone.py | (1,0,0,n), (1,1,0,n), (0,1,0,n), (1,0,1,n), (0,0,1,n), (1,1,1,n) | all 6,044 of <= 5 each | smallnone.txt |
| blocks.py | (0,n) to 7 letters; (0,n,1), (0,n,0), (0,n,n), (0,0,n), (n,0,n) to 6; ten lists of four kinds to 5; nine lists with random words of <= 10 letters | all lines | blocks.txt |
| alllists.py | all 9 lists of two kinds | all 8,219 of <= 6 each | alllists.txt |
| alllists.py | all 27 lists of three kinds | all 2,855 of <= 5 each | alllists.txt |
| alllists.py | all 81 lists of four kinds | all 563 of <= 4 each | alllists.txt |
| alllists.py | eight lists with a 1 below an n, random words of <= 9 letters | about 600 each | alllists.txt |

## 5. What is new in (1, n, x)

Two effects that do not occur in the smaller lists; the first failing words were 0 3 7 10 and 0 4 6 4.

* **0 3 7 10 and 0 4 7 have the same rank** in (1, n, n), that of 0 3 5 7 without limits; but behind 0 4 7 the piece 3 7 10 adds something: 0 4 7 3 7 10 has the rank of 0 3 5 7 2 5 7 9 [tested, given the calls]. I took this for a proof that no fixed piece can stand for 3 7 10. That is false: 2 5 7 9 does both, because 0 2 5 7 9 has the rank of 0 3 5 7.
* **0 4 6 4**: a point of kind 3 refers to everything before it, read one level higher (rule (d) of NOTE-7). So the row before it occurs twice in the translation, in two readings.

## 6. What is left

* A proof. For (0, n) the plan of NOTE-9 and NOTE-10 looks applicable: the leaf of kind 2 passes points of kind 2 only, and these go to points of kind 1 [not tried].
* `alllists.py` on longer words; it carries the row outside, and I did not look for a child-by-child form beyond section 3.
* Limits of 2 and more: untouched.
* Until proved, use section 3 as a tested rule only; `alllists.py` as a guess that has passed short words.
