# audit-combined-24: second reading of `rows-cover-models` (`RoadWeakBaseRcm*`)

24 December 2026, Claude (Opus 5.6), subagent; not the author of the modules. Read: commits 9c57c15 to 3366b55.

## Errors, weak points, missing

1. **No error in the modules.** Definitions and theorems say what the note says.
2. **Outside the canonical codes `rcv_clash` is false** [computation]. The note says only that nothing is proved there. Among 666 recognized Mixed tapes (one source per tape, at most 200 rows, none chosen for the purpose) there are 45 pairs in which U is covered by V and V has the smaller value; both tapes are not canonical in each of them. The smallest pair by rows, 58 rows each without the stem:
   `U = r(m(r s, s, (s, s), (1,2,2,4,3)))`, `V = r(m(r s, s, (s), (0,1,2,1,4)))`. So the hypotheses `Cod U`, `Cod V` cannot be left out. Not checked in Lean.
3. **The Mixed page** does not say "canonical" in the sentence on `Rcm.rcv_clash`; it follows only from the context. By item 2 the word matters. Text below.
4. A tape without a root is covered by every tape, by the definition. Among the canonical codes this is the tape of the seed only [computation, on the sample]; there it is right, since the seed is the least one (`seed_cov` in `scratch/Rd.lean`).
5. In Lean `RCv` and `RCov` are still not compared. On the sample `RCv` holds for 358,601 pairs of different tapes and ⊑ for 400,271 (`rows-cover`). By the count and `rows-cover`'s "⊑ in each case with embedded trees", `RCv` is there strictly contained in ⊑ [computation].

## The questions

**Does the definition use rows only? Yes.** `scratch/Rd.lean` collects all constants on which the definition of `RCv` rests (values of definitions, types of theorems that fix a chosen function): 123 constants of the project, all about the model, coded lists, the shape, name and first entry of a row, the pointers, the parent row. Not among them: the parser `prs`, `srcT`, `can`, `cp`, the comparison `cE`, `prt`, `RR`, the trees `th`, the reader `Rd`, `Emb`, `Cod`, `HP`, `cLt`, `Cov`. The levels and pointers are bounded properties of the rows; the number of steps in `Blw` and the map f are unbounded, and f is coded, so `RCv` is Σ⁰₁ as written.

**By hand:** `CM.st` is asked for the seven pointers at the rows at or below the root. `Lvc` and the clause on the root are conditional on a level existing; by `Lst.uq` there is at most one. In the sample every piece and every kid row has one. That a map can be replaced by "some w at or below q for each p" needs that no row has two parents: `ptr_uq`, all 49 pairs of pointers are treated.

**Is it satisfied by more than equal tapes? Yes.**
* [Lean, scratch] In every model the tape of the seed is covered by every canonical code (`seed_cov`).
* [computation] `scratch/rcv.py`, `rcv.cpp`: the relation written again from the Lean definitions, not from `ptr.py`, with Lean's rule for the named place. On all ordered pairs of the 6369 canonical tapes of `rows-cover`: each tape covers itself; **358,601 pairs of different tapes, exactly the number of pairs with embedded trees, as `rcv_iff` says**; none against the order. This was missing in the note ("`RCv` itself was not run on examples").

**Is it clear on the pages that this is not `RCov`?** On the Mixed page yes ("of the same kind but with another map"). The RCA₀ page does not mention `RCov`, so nothing can be confused there. **That only canonical codes are covered?** On the RCA₀ page yes ("for canonical tapes"), in `ROADMAP-DETAILS.md` yes; on the Mixed page see item 3.

**The dagger sentence** at the head of the RCA₀ page named `Rcm.*` with modules and axiom file; correct. `Onl.*` was entered by me and has been read since by `audit-combined-25`. With this reading `Rcm.*` leaves the list of daggers.

## The proofs, as far as read

`rcv_iff`: from left to right `emb_of_map`, an induction on the tree of V over all rows y above f(i); the case "raise on the left only" is excluded by the levels. From right to left `map_of_emb`; the parent row is unique, so the map is built from the root down. `rcv_clash` = `rcv_iff` and `emb_value` (from `emb_mono`); no KT(Σ) among the hypotheses. `rcv_good`: KT(Σ) pulled back along U ↦ `th 0 (ex U)`. `no_descent_of_rcv`: `break_rcv` for the good pair; the hypothesis is the covering principle, not KT(Σ). I did not read the modules `RcmLink`, `RcmRow`, `RcmWord`, `RcmKid`, `RcmBlk`, `RcmMain` line by line; they are only means of proof.

## Checks

`scratch/Ax.log`: 913 declarations with the internal ones (675 without them in the note), only `propext`, `Classical.choice`, `Quot.sound`. `scratch/Rd.log`: exit 0. `scratch/kernel.log`: kernel replay, 11 of 11 exit 0. `scratch/canon.log`, `scratch/all.log`, `scratch/all-rcv.log`: the two runs.

## Suggested text (not carried out)

`lanes/main/mixed/EXPOSITION.md`, old:

> If U is covered by V in this sense, then V is not before U

new:

> If U and V are canonical and U is covered by V in this sense, then V is not before U

`ROADMAP-DETAILS.md`, old:

> [Lean, no second reader, `lanes/main/agents-2026-12-23/rows-cover-models/NOTE.md`; for canonical codes only; not compared in Lean with `RCov`]

new:

> [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-24/NOTE.md`; `lanes/main/agents-2026-12-23/rows-cover-models/NOTE.md`; for canonical codes only, for other recognized tapes "covered excludes before" is false, 45 pairs among 666 tapes [computation]; not compared in Lean with `RCov`]
