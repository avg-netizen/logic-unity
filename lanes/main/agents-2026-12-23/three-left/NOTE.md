# three-left: the three tapes over S(2,3,4,5), and how far the frame goes at width 5

Claude Opus 5.6, 2026-12-24. S = (0,1,2)(0,1,2,3)(0,1,2,3,4); P = S(2,3,4,5)(2,3,4,5,6); F = S(2,3,4,5)(0,1,2,4,5,6)/3; s = `nativeStartSup`, the supremum of the ranks of the starters = rank of F.
Modules in `CrossRepo/`: `RoadRankThreeLeft`, `RoadRankThreeLeftDouble`.

## 1. What is missing

- **(W) stays open, also at width 5.** Everything here is a lower bound or the existence of a rank.
- **D₂ = P(4,5,6,7)(4,5,6,7,8) has no rank by a theorem found here**, and so no later tape of the chain of section 4. Section 5 says what the frame lacks.
- "X reaches Y" (calls, and cuts behind a row) gives rank X ≥ rank Y if X has a rank. "X does not reach Y" says nothing on ranks. The searches of section 4 are about reaching only.
- No value of a rank was found: not for P, not for the five tapes of section 2. For the one with (0,1,4,5,6) the bound is that of `above_two`.
- The argument in section 4 that no ranked tape reaches the whole chain is on paper, not in Lean.
- The programs are not proved. `RoadRankThreeLeftDouble` names s by Gemini's `nativeStartSup` and uses his `narrowRanks_add_omega_le`.

## 2. The three tapes have a rank [Lean, no hypotheses]

Last row (2,5,6): `c_ranked`. (0,1,3,5,6): `root_ranked`. (0,1,4,5,6): `unit_ranked`. From the first, by calls, also (0,1,5,6) and (1,5,6): `c_ranked_two`. All five were among the open tapes of `width-five-85`; with P, 72 tapes in 46 cases are left there.

What the calls look like (`scratch/run3.txt`): the tape with (0,1,3,5,6) goes to (3,5,6)(3,5,6,7), that with (0,1,4,5,6) to (4,5,6)(4,5,6,7)(4,5,6,7,8). So after S(2,3,4,5) a row (x,n,n+1) with x = 3 or 4, and then the seed or S again with the names x, n, n+1.

`tall_frame` does not contain them as it stands. In the linked copy the row (x,n,n+1) is a row of the *outer* site that aims into the inner one: at its name c (x = 2), at its root block (x = 3) or at its unit (x = 4). No new kind of row is needed, only this:
- `open_stem`, `outer_block`: the inner site is opened over a place of the outer one, and there blocks of the outer site may be used.
- x = 2: `Stem.child` (library). x = 3: `rooted_receive` (library). x = 4: `rep_block` of `link-frame`.

## 3. The largest supremum proved at width 5 [Lean, no hypotheses]

**`five_double`: s·ω + ω ≤ `narrowSup 5`**, and **`above_large`: the rank of P is at least s·ω.** Before: s + ω.

- `double`: U a valid stable tape whose rows after the first have length ≠ 3, n its next address. Then U(0,1,2,n,n+1)/2(2,n,n+1,n+2)/1 reaches U with the linked copy of U above it, in two calls. So its rank is at least twice that of U, if the linked copy of U has a rank (`double_rank`).
- `chainTape k`: k copies of (0,1,2,n,n+1)/2(2,n,n+1,n+2)/1(0,1,2,n+1,n+2,n+3)/3; one copy is F. The frame gives them and their linked copies a rank (`chain_ranked`, `chain_lam`), and with k copies it is at least s·k (`chain_large`).
- P reaches each of them (`above_ge_chain`).

The condition on rows of length 3 is needed for the statement as it is: for such a U the program finds other rows after the two calls (`scratch/double.py`).

## 4. Past P: a chain at width 5 [computation, and one argument on paper]

**The family.** D_k = S and then, for j = 1, …, k, the rows (2j,2j+1,2j+2,2j+3)/1(2j,…,2j+4)/2. D₁ = P. Width 5, 3 + 2k rows, all stable (tested to k = 4).
For k ≤ 6: D_{k+1} reaches D_k, D_k(0,1,2,n,n+1)/2 and D_k(0,1,2,3,n,n+1)/3 (n the next address), whose entries are the finite sums D_k + D_k + …; D_k does not reach D_{k+1} (`scratch/chain.txt`). So if all have ranks, they grow strictly.
Between P and D₂, each reached from the next (`scratch/fam.txt`): sums of P; P(0,1,2,3,6,7)/3; P(2,3,6,7); P(2,3,6,7)(2,3,6,7,8); P(0,1,2,4,6,7)/3; P(0,1,2,5,6,7)/3; P(2,3,4,5,6,7)/3; P(4,5,6,7); D₂. Four of these have width 6, three of them with a limit row at the end; D₂ reaches them all.

**Is there a sign of a ceiling?** None was found, in the sense of reaching:
- None of the 35486 stable tapes "S and three rows", rows of any length, that do not begin with P reaches P (`scratch/six.py`, `six.txt`); nor does one of the 497 with S and two rows, except P.
- One row of any length after D₁, D₂, or after these and the next pair: some of these tapes reach D_{k+1}, none reaches D_{k+2} (`scratch/ceil3.py`). After D₃ one such row can lead to D₅:
- The wide ones among them go over into tapes of the chain. Example: D₃(0,1,2,6,8,9,10,11)/4 has width 8, and its first call is D₅, a longer tape of width 5. With 4 in place of 6 it is D₄ (`scratch/ceil4.py`; k ≤ 3).

**No stable tape with a rank reaches all D_k.** [on paper] Suppose X does. X is not a beginning of the chain, since then X and some D_k would reach each other. Cut X behind its first row that differs from the chain; the tape still reaches all D_k, and it can do so only through its calls. If its rule is not rule 4, its one call reaches all D_k.
If it is rule 4, with copies of the rows from a on, the calls begin alike and differ from the chain at the first or second copied row: there the chain has (2i,2i+1,…) with new names, while a copy keeps names below a, or has the wrong length. So one common beginning of the calls reaches all D_k. In both cases one gets a tape below X with the same property, and so on without end; a tape with a rank has no endless run.

This does not say that no rank is above those of all D_k: a tape can have a large rank and not reach them. So it is a sign, not a proof, that width 5 has no ceiling from a wider tape; and it does not say that the D_k go up to U.

## 5. What the frame lacks for D₂

It must have the rows of P in a history: the row (b,i,a,a+1,a+2)/2 after the pair (b,i,a,a+1)/1, in a unit, at every nested site.
Its call, by program on 3000 random lists (`scratch/big.txt`; h, b₀, c the site, b the base, i the root block, k = a+1):
- b = c: always (h,b₀,b,a,k,k+1)/3(h,b₀,b,i,a,k,k+1,k+2)/4(h,b₀,b,i,a,k,k+1,k+2,k+3)/4, in some lists followed by moved rows of the unit. The frame has the first two; the last is not in it, and it is the next to be called.
- with m aims (m = 1, …, 4): at least m+3 rows, the longest with 2m+9 entries. The run of D₂ has such rows after four calls, the longest with 17 entries.

So the next step: rows (h,b₀,…)/l that contain the whole list of aims, of every length, in place of `face`; first their calls (when is there no copy, what is copied), then `tip_replay` and `Good` for them. For the sums P + P + … the case b = c may be enough: there the site keeps b = c. That was not proved.

## 6. Texts for the pages (not entered; each old text occurs exactly once)

`lanes/main/OPEN-TARGETS.md`, line n = 5:

Old: `6 more have a rank, but its value is not known (`RoadRankFiveRows`, our own, checked N:read-five-rows; `RoadRankTopEntries`, our own, N:top-entries, no second reader yet); for the other 150 without a value no theorem was found that gives one. The sixth is S(2,3,4,5)(2,3,4,5,6); its rank is at least that of every starter, so the supremum at width 5 is at least that of the starters + ω (`five_starts`). This is a lower bound; it does not decide the case n = 5`

New: `11 more have a rank, but its value is not known (`RoadRankFiveRows`, `RoadRankTopEntries`, `RoadRankThreeLeft`, our own); for the other 145 without a value no theorem was found that gives one. One of the 11 is P = S(2,3,4,5)(2,3,4,5,6); with s the supremum of the starters, its rank is at least s·ω, and the supremum at width 5 at least s·ω + ω (`five_double`, N:three-left). This is a lower bound; it does not decide the case n = 5. Next: the tape P(4,5,6,7)(4,5,6,7,8), the second of a chain D_k at width 5; whether it has a rank is open`

`lanes/main/BLOCKED-OPUS56.md`:

Old: `with `top-entries` 77 and 49.`
New: `with `top-entries` 77 and 49, with `three-left` 72 and 46.`

Old: `(`three-left`) | 3 | B | running since 15:25 |`
New: `(`three-left`) | 3 | B | no stop; all three have a rank, and two more [Lean, `RoadRankThreeLeft`]; the supremum at width 5 is at least s·ω + ω, s that of the start tapes [Lean, `RoadRankThreeLeftDouble`]; past P there is a chain D_k at width 5, D₂ = P(4,5,6,7)(4,5,6,7,8) is open; (W) open |`
