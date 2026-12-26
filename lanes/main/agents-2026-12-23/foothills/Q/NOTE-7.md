# Foothills Q, seventh climb: comparing words when the reach has limits

Lane C, 26 December 2026. No safeguard stop. General copying system, one row of letters, no tapes. System: `RoadFootWords.call m k w`; kind = jump − 1; a list such as (1, none) gives the limits of kinds 1, 2, …. Read with `NOTE-6.md` (no limits).

## Verdict

1. **[Lean] The order sees every limit.** `RoadFootSwap.limits_differ`: if two lists differ at any jump ≥ 2, there are two words that they order in opposite ways. The sizes do not see this: from 2 on all limits give 0 N the same rank (`RoadFootWords.two_is_enough`), and limits 0 and 1 below a later one ≥ 2 do not count (`RoadFootRule.start_eq`, lane B).
2. **[tested] A rule for the order** for three families of lists: all lists of 0 and none; lists (…, none, m) with any finite m for the last kind, and 0 or none before; the list (1, none). All lists named in the order are among them.
3. **Not covered:** a finite limit ≥ 1 on a kind that is not the last, except (1, none); a finite limit ≥ 1 on the last kind n ≥ 2 if kind n − 1 has a limit. Smallest open lists: (2, none), (1, 0), (0, 1), (1, 1). So there is no rule for *all* lists.

## 1. Why there can be no common order [Lean]

Jump j with limit n. W = 0 j 2j … (n+2)j. U = the first call of W without limits (two copies). V = U and one more letter of jump 1. For j = 2, n = 1: W = 0 2 4 6, U = 0 2 4 5 7 9, V = 0 2 4 5 7 9 10.

* With the limit n, the calls of W are its beginning and the calls of U. So W and U have the same rank (`same_rank_u`), and V is greater.
* With a greater limit, or none, V is reached from W, so V is smaller.

The limits of the other jumps are arbitrary. I had hoped for "less reach may identify words, but never swaps them", so that one order would do for all lists. That is false for every pair of limits.

## 2. The rule

One sentence for the three families: **a letter counts for what it can reach.** In detail, for the value of a row, child by child ("replace, do not delete", as in NOTE-6):

* **(a) Levels.** Only a kind without limit (from below: the next one after a block) opens a level of collapse. The kinds between two such kinds are one block. In a block the kinds with limit 0 act like Veblen functions of the row before them: they see only their own contents.
* **(b) Closing.** A leaf that no longer reaches the outside, but only some row r inside, does not stay open. It counts as a point of the ground kind whose contents are the value of r, cut at this leaf.
* **(c) Raising.** A later letter that copies a point around such a closed leaf makes the leaf reach more. It raises the closed value; the letter itself is written only if it adds something.
* **(d) Anew.** A letter of limit 0 in a row of a higher level refers to everything before it. The lower part of the row is computed anew, not appended.

The exact definitions are the programs: `rows/limits.py` (0 and none; a, d), `rows/limlast.py` (last kind with limit m; b, c; for one kind alone `limfin.py`), `rows/limfirst.py` ((1, none); b, c and one more point: a point of kind 2 seen behind a greater closed value joins the kind-2 row of that value).
With one kind and limit m: depth d = number of points of kind 1 around the row. A leaf at depth d ≤ m is open. At depth d > m it is closed on the row at depth d − m.

The three programs are not one formula. That (a) to (d) are one principle is my reading, not a theorem.

## 3. Tests

Conditions for each list, as in NOTE-6: every step goes down ("not down"), and no value of a tested word lies between a word and its steps ("left out"). If both hold for all words, the values are ordered as the ranks (`RoadFootOrder`). They were tested on short words only, with finitely many copies.

| lists (n = none) | program | words | failures |
|---|---|---|---|
| (0,n), (n,0), (0,0) | limits.py | all 62,040 of ≤ 7 letters | 0 |
| (0,0,n), (0,n,0), (n,0,n), (0,n,n), (n,n,0), (n,0,0) | limits.py | all 26,607 of ≤ 6 | 0 |
| (0,0,0), (n,n,n) | limits.py | all 2,856 of ≤ 5 | 0 |
| six lists of four kinds, 0 and none | limits.py | all 6,045 of ≤ 5 | 0 |
| (0), (1), (2), (3) | limlast.py | all 52,787 of ≤ 8 | 0 |
| (1), (2), (3), deep words 0 2 4 6 8 … | limlast.py | 25,173 with ≤ 5 letters more; for 2 and 3 also 9,276 after 0 2 … 12 | 0 |
| (n,1), (n,2) | limlast.py | all 62,040 of ≤ 7; deep: 9,914 and 17,031 | 0 |
| (0,n,1), (n,n,1), (0,n,2), (n,n,2) | limlast.py | all 26,607 of ≤ 6 | 0 |
| (n,0,n,1) | limlast.py | all 6,045 of ≤ 5 | 0 |
| (1,n) | limfirst.py | all 62,040 of ≤ 7; deep: 8,108 and 11,987 | 0 |
| 13 of these lists, random words of ≤ 14 letters: only "steps go down" and a rough look for gaps | | 5,000 each, 20,000 for (1,n) | 0 |
| (2,n), unfinished | limmid.py | all 8,220 of ≤ 6 | 21 left out |

All at once: `rows/table.sh`; output `rows/results/table.txt`. Two longer runs (9 letters) ended without result, at the memory limit. The rule also gives the pairs of section 1 as proved in Lean (one kind, n = 0 to 4).

On the way each of the three programs had about five to seven wrong versions, each refuted by short words. So the rules are fitted to failures; a gap at greater length is possible, most likely for (1, none) and for m ≥ 2.

## 4. The theorem for 0 N as a special case [tested]

The size of 0 (t+2) is the order type of all values of the list. Lane B's theorem says: for a last limit ≥ 2 or none it is the rank of 0 (K+2) without limits, K the number of kinds with limit ≥ 2. Below is the check of "at most"; "at least" is in Lean (`RoadFootBetween`, `RoadFootRankTable.below`) and was not tested here.

* **Lists of 0 and none, last one none:** `rows/swallow.py` maps values to words without limits, one kind for each block. A point of kind k > u in the block {u, …, t} becomes a point with a fixed small beginning in the next kind, and the next level starts above all of these. The map keeps the order: nine lists, all words of at most 6 letters; 120,000 random words of at most 13 letters. 0 failures.
* **(1, none):** `rows/swallow1.py` maps the values into one kind without limits; 18,243 ranks (all words of at most 7 letters) and 20,000 random words. 0 failures, and every image is a value again.
* **(…, none, m), m ≥ 2:** nothing to test: a limit never gives more than no limit (`RoadFootReachMono.less_reach`), and with (0, none, m) ≤ (0, none, none) one is back at the first case.

So the rule agrees with the theorem wherever the theorem speaks and the rule is defined.

## 5. Dead ends and the next gap

* One order for all lists: impossible (section 1).
* Closed values that see an open point outside as a separate class above everything: refuted (0 2 4 6 5). The copy goes into a point of kind 0, so nothing outside is visible in it.
* **(2, none)**, `rows/limmid.py`, unfinished: with (b), (c) and the rule without limits for kind 2, the first failure is 0 3 5 7 3 against 0 2 5 7 9 5. What seems to be missing [guess]: the joining of kind-2 rows also through a point of kind 1.
* The list (none, …, none, 1) is being proved in Lean by lane D, with a simpler form of the rule.

## 6. For another agent

*To see whether two systems order things alike, take a term in one system and its own first step in the other. If the small system cannot tell the two apart, one more letter turns the order round.*
