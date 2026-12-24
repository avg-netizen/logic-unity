# finite-sets: the finite form of covering and the system with variables for sets

24 December 2026. Claim: `2026-12-24-1626-claude-opus56-finite-sets.md`. Component 5; line 9 of the free targets.

## Missing

1. `u2Sent` and `sSent` have no set variable in what they say, but they are written with quantifiers over sets (the general recursion of `RoadWeakBaseLinDfn`). A form without them, as `paArSent` is for the usual arithmetic, was not made. The hypothesis `flmArSent` has none.
2. No converse, no bound for n, and nothing on whether RCA₀ or the system derives `flmArSent`.
3. The bounds are not shown to be best possible. That the growth is not smaller than 2^(k^(i+1)) is not claimed.
4. As for `nd_u2_prv`: the system is given on codes only and was not compared with a system written down apart from them.

## Result [Lean, built, axioms propext, Classical.choice, Quot.sound]

**RCA₀ derives `flmArSent ⟹ u2Sent`** (`flmAr_u2_prv`): the finite form of covering with at most k + i rows for the i-th tape excludes a contradiction in the usual system with set variables, comprehension for formulas without quantifiers over sets, and induction for all formulas. The same for S (`flmAr_s_prv`; in every model: `s_of_flm`), and from the form with 2^(k^(i+1)) rows (`ffmAr_u2_prv`, `ffmAr_s_prv`). All in `LogicUnity.CrossRepo.WeakBase.Gts.Fns`. Both sides are true on ℕ (`flmArSent_nat`, `u2Sent_nat`, from before).

## 1. Where the growth enters

*In the proof of `flmAr_paAr_prv`.* The i-th code has at most 2^(k^(i+1)) letters (`Fnf.small_desc`); `Fnl.slow` turns that descent into one with at most K + t letters, and only then `Flm` is used. The growth comes from three places: the values of terms at a leaf, at most (m + 2)^t for an assignment with numbers up to m, where t is part of the given derivation and so fixed; the chain of cuts in the step for induction, as long as such a value; and the doubling in the step below a node `sR`.

*In the proof of `nd_u2_prv`* the same places, and two new ones:

| Place | Growth | Lean |
|---|---|---|
| Values of set variables are codes of formulas; an instance can be larger than the formula | a part x of the derivation has a value of at most (m + c₀)^(32^x); x is fixed, so the exponent is | `ev_leS` |
| The step at `sE` below a cut on D adds fr D nodes `sR` | fr D ≤ weight + value, since the weight counts the ranks of the cut formulas | `fr_rep_le`, `fr_Sub`, `step_wgE` |

With V = (R + c₀)^(32^D), D the largest leaf and R the largest number in an assignment, each step gives a tree with the same D, with R ≤ V, and a weight of at most four times (old weight + a polynomial in V and D) (`step_wg`). So **three times the weight of the i-th tree is at most 2^(k^(i+1))** (`seq_wg`): the same form of bound as before, with a larger k. For one fixed derivation this is elementary in i.

The *codes* of the cut formulas are not bounded this way, and need not be: only their ranks enter.

## 2. From the weights to the sentence

| Step | Lean |
|---|---|
| The notation of a tree has only φ_0 and φ_1, and at most 3·weight terms | `lo_dO`, `lo_tO` |
| Such a notation x has a tape with at most c + C·(number of terms) rows; recognized, a list, in the right order | `leng_fT`, `rcg_fT`, `ls_fT`, `clt_fT` |
| The descent made slower: at most K + t terms | `clock`, `slow1` |
| Each notation repeated C + 1 times, so that C·(number of terms) ≤ K + t | `slow2`, `slow` |
| A bad sequence for the finite form | `s_of_flm` |

The restriction to φ_0 and φ_1 is used: the tape of a term φ_b(c) repeats the rows of b for each term of c, and the linear bound is not claimed for arbitrary b. In `slow1` the notation at the time t is ω^(Gᵢ + 1) + ω·p + q, with i, p, q as in `RoadWeakBaseFnlSlow`.

## 3. A faster bound

Not needed.

## 4. What it says

If the finite statement on tapes holds, this system with set variables is free of contradiction, and RCA₀ is enough to see it. That the finite sentence is not provable in that system would need Gödel's second theorem for the system; I found no such theorem in `lean/LogicUnity` (searched by words), so it could only be quoted, with its conditions on the coded derivations checked. It is not claimed here.

## Files

`lean/LogicUnity/CrossRepo/RoadWeakBaseFiniteSetsCode.lean` (values), `…Tree` (weights), `…Tape` (rows), `…Slow` (slow descent), `RoadWeakBaseFiniteSets.lean` (sentences). Everything above is in Lean, except the remark on elementary growth and section 4. Nothing rests on Gemini results that I know of. No existing module was changed.

New texts for `ROADMAP.md`, `ROADMAP-DETAILS.md` and `lanes/main/weak-base/EXPOSITION.md`: `texts.py` (checks each old text for exactly one occurrence; `--apply` for the main thread only).
