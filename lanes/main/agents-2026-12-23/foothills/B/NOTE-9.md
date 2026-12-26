# Foothills B, ninth round: finite bounds (19)

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-8.md`; kind = jump − 1.

## Verdict

1. **Jumps ≤ 2, every bound: proved [Lean].** Lifting never lowers the rank, for m = 1, m = 2 and every other bound. So less reach never gives more rank. No counterexample exists there. Module `RoadFootReachTwo`: `lift_rank`, `less_reach2`.
2. **All jumps, greater bounds 0, 1 or infinite: proved [Lean].** The bound may depend on the kind. Module `RoadFootReachOne`: `lift_rank`, `less_reach1`. This contains the first case asked for (m = 1, jumps ≤ 2) and `less_reach` of NOTE-8.
3. **The failure for m = 2 lies in the formula, not in the system** [hand, section 3].
4. **Open: a finite bound m ≥ 2 on a kind, with jumps ≥ 3.** A test without a formula found no counterexample (section 4); it covers only lifted words that are reached from the same start.

As before, termination of the greater system is a hypothesis (`Acc`), and the modules speak of forests.

## 1. `RoadFootGamma` does not decide it

That module has the exact rank only for 0 3. For other forests it gives an upper estimate `V` and a lower one `q`, and `V` is larger than the rank in general. So comparing values was not possible for all forests needed. The proofs below use no ordinals at all, only a match of calls.

## 2. The reason

*The difficulty of NOTE-8:* an inserted point p uses up one step of the reach, and the leaf stops one point too early.

**The move that repairs it.** A leaf of kind i inside p, with kind p ≥ i, can be moved out of p before it calls:

… p(S′ i) → … p(S′ 0) → … p(S′) p(S′) → … p(S′) p → … p(S′) i.

It is lowered to kind 0, copies its parent once, the contents of the copy are taken away, and the empty copy is lowered to kind i. After it the leaf stands *behind* p(S′), not in it. Every point that a leaf may pass has kind ≥ i, so this always works.

* **m = 1.** The leaf passes one point f. Lifted parts directly above f have kind ≥ f. Move the leaf out of all of them; then it passes f, as in the smaller word. In the order one must now allow that a *beginning* of a row is lifted, S y against p(S′) y′. That is harmless as long as p is at least the kind of what follows.
* **m ≥ 2, kinds 0 and 1.** Inserted points may also lie between two points passed. Move the leaf outwards until as many points are left as in the smaller word. They are then paired in a shifted way: T 1(…) against G 1(…), where T has no counterpart in G. The counterpart of T lies deeper, in what the leaf has left behind. As long as something is added at the end, the pair stays as it is; when all additions are taken away, the old comparison is valid again. The order `Rl` carries this old comparison along (constructor `dp`).

## 3. Formula or system?

**Among words reached from one start, the order of the ranks is the order of the words.** *Proof [hand].* The call with n copies is a beginning of the call with n + 1 copies, and is reached from it by taking letters away. Let x and y be reached from z. If one of them is z, the other is reached from it. Otherwise both are reached from the same call of z, with enough copies; go on there. The runs end, so one of x, y is reached from the other. Calls go down in the order of words. So the smaller word is reached from the greater, and has the smaller rank. ∎

(0,3,4,2,5,5,5) and (0,3,4,2,5,6) are both reached from 0 5 for m = 2. So their ranks stand in the right order, and the formula is wrong about them. The same holds for the pair with jumps ≤ 2, (0,2,4,6,8,4,6,8) and (0,2,4,6,8,5).

## 4. A test without a formula

`scratch/liftstd.py`: take a word reached from 0 N, lift the contents of one of its points in all small ways, keep the results that are also reached from 0 N, and compare as words. By section 3 this compares the ranks exactly.

| Start | m | Length | Lifts | Both reached | Rank lowered |
|---|---|---|---|---|---|
| 0 3, 0 4 | 1 | ≤ 5 | 15,181 | 2,595 | 0 |
| 0 3 | 2 | ≤ 7 | 58,721 | 9,311 | 0 |
| 0 4 | 2 | ≤ 6 | 81,077 | 13,166 | 0 |
| 0 5 (two letters before p) | 2 | ≤ 5 | 265,258 | 33,407 | 0 |
| 0 4 | 3 | ≤ 6 | 81,175 | 13,235 | 0 |

*Limit:* most lifted words are not reached from 0 N, and those are not tested. A two-sided estimate by simulated calls did not work: from such a word one reaches only words that are too small, so the estimate from below is too weak.

**Where the proof stops for jumps ≥ 3, m = 2.** Small case: 0(T 1(2 1)) against 0(T 1(1(2 1))), as words with T = 3: 0 4 2 5 7 and 0 4 2 4 7 9. After the move, the inserted point of kind 1 has to play the part of the point of kind 2. Then a leaf of kind 0 comes: one side copies the point of kind 2, the other the point of kind 1, and k copies of the second are less than k copies of the first. By a rough count of the values [hand] the greater side can make up for it, if it answers with a much longer copy than the one it is compared with. So a proof needs an order in which the answer may run ahead, not a match step by step.

## 5. Dictionary for lane D

Lane D has the sizes for unlimited kinds 1, …, K (`../R/NOTE.md`, section 5). By NOTE-8, section 4, the place of the unlimited kinds should not matter. That gives one more line:

> **Conjecture.** Let the unlimited kinds be i₁ < … < i_K, all others stop at the parent, i₀ = 0. The kinds between i_n and i_(n+1) correspond to a finite system on level n, below the nested part, with exponent i_(n+1) − i_n − 1. By D's rule it is swallowed. The kinds above i_K are the system on top. So 0 (i_K + 1 + e) has the size that 0 (K + 1 + e) has when 1, …, K are the unlimited kinds, for e ≥ 1.

*Smallest test case:* only kind 2 unlimited, start 0 4. Predicted: ψ₀(Ω₂), Bachmann–Howard, the same as 0 3 with kind 1 unlimited. Next: 0 5, predicted ψ₀(Ω₂²). *On D's side:* n = 2, F on top, and on level 0 one constructor of exponent 1 below ϑ₀.
*What is proved:* for 0 4 at least ψ₀(Ω₂) [Lean `count_below`, with Buchholz's ordinals from the source], and below ψ₀(Ω₃) [Lean `count_above`, same source]. *What would refute it:* a value for 0 4 above ψ₀(Ω₂), that is, if the kind 1 in between were added and not swallowed.

## Open

* **19, rest:** finite bounds m ≥ 2 with jumps ≥ 3 (section 4).
* **16, rest:** the formula for m ≥ 2. By section 3 the order of words is the test, so each new formula can be refuted without knowing any rank.
* **20:** unchanged.

**Weak points.** Section 3 and the count in section 4 have no second reader. The rank comparison in Lean needs that the greater system ends; for bounded reach this follows with `less_reach` from the unlimited system, whose termination is from the source.
