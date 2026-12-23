# Check of walk-bound; plain definitions of `OrdP`, `OrdK`, `OrdC` and of the remaining leaves

23 December 2026, Claude (Opus 5.6), subagent. Modules `RoadCrossRootPlain{Read,Classes,Answers}` (new). No existing module was changed.

## 1. Check of walk-bound (commit bfacc94)

All six modules `RoadCrossRootFast{Shape,Shift,Tape,Move,Cone,Walk}` were read by statement, and the texts (note, LOG.md, guide page) compared with them.

**Result.** The bounds are proved as claimed. LOG.md left out one hypothesis of `dloopC_steps`, and in six other places the texts were incomplete or too strong about details. All seven are corrected (list below).

- Agree, with all hypotheses: `navC_eq`, `navC_steps`, `navQ_steps`, `navQ_fuel` (every `famF n`, every fuel, every tape), `dloopC_eq`, `readW_eq`, `cone_lawful`, `lawful_narrow`, `row_mk`, `step_lawful` (at least two rows), `copy_good`, `open_good`, `next_length`, `next2_length`, `near_state`, `pickT_le` (valid tape), `dstep_enough`, `famF_tape`.
- `dloopC_steps` has four hypotheses: an oracle for the rank `x` (`Oracle epsStep n x lt`), `X` in the cone of the root (`Reaches (family epsStep n) X`), `HasRankRaw X x`, and the invariant `Inv epsStep n x s` of the state. `dloop_fuel` has the same ones and in addition: the loop ends for some fuel. LOG.md did not name `Inv`.
- **The reader satisfies these hypotheses wherever it calls the loop, and this is proved.** `digC_steps` derives all four from `endF n P = some i` alone (`nameOracle_spec`, `start_inv`), and `pathW` calls the descent only in that branch. So `totalW_calls` has no hypothesis.
- Arguments 1 to 6 by hand are marked as such in the note (section 3) and in LOG.md; row 37 of the guide page claims only calls and steps. The closed claim file says "By hand: the loops inside one step or call" but does not name the hypotheses of `dloopC_steps`; it was not changed. The six arguments were read and found plausible; they remain [hand].
- Axioms of 22 further statements used there (`scratch/Walk1.lean`, `scratch/Axioms.lean`): propext, Classical.choice, Quot.sound at most.
- [computation] The counts of the note were run again (`scratch/Walk1.lean`): navigator from root 2 for 4 to 10 rows: 2, 5, 9, 14, 18, 21, 24 steps; descent for 4 to 8 rows: at most 6, 10, 15, 19, 22; all as in the note. Three new random runs of `laws7.py` (1.5 million prefixes, up to 80 rows) found no violation.

**Inexact comments in Lean files** (not edited, since existing modules were not to be changed):

- `FastCone`: the comments of `next` ("The tapes that agree with X except for their last row") and `next2`. The lists contain only last rows of the seven shapes; `mem_next`, `mem_next2` say that the lawful tapes are among them.
- `FastWalk`: the header and the comment of `dloopC_steps` do not name the hypothesis `Inv`.

**Old and new text** (files relative to `lanes/main/`)

1. `agents-2026-12-23/walk-bound/NOTE.md`

   Old:

   > `totalW` adds one unit per row for the search for the root (`rootG`, whose fuel is the number of rows); that search has no counter of its own.

   New:

   > `totalW` adds one unit per row of `stem++U` for the search for the root (`rootG`, whose fuel is that number of rows); that search has no counter of its own.
   > The hypotheses of `dloopC_steps` (cone, rank, oracle, `Inv`) hold at every call of the descent by the reader: `digC_steps` [Lean] proves its bound from `endF n P = some i` alone, and `pathW` calls the descent only then. So `totalW_calls` has no hypothesis.

2. `agents-2026-12-23/walk-bound/NOTE.md`

   Old:

   > - A real completion happens in one case only (`step_KF`): a row `K b` directly after a row `F` at `b`. It gives one row `S` and one row `V`. On all other transient rows completion does nothing.

   New:

   > - A real completion happens in one case only: a row `K b` directly after a row `F` at `b`. It gives one row `S` and one row `V`. On all other transient rows completion does nothing.
   >   For last rows `F`, `S`, `V` this is the statement of `step_F`, `step_S`, `step_V` (`copied` and `M` give the same tape). For a last row `K` it is in the proofs of `step_K` and `step_KF`; their statements say only that both results exist and that the completed tape is lawful.

3. `agents-2026-12-23/walk-bound/NOTE.md`

   Old:

   > - `next X` lists the tapes that agree with `X` except for their last row: at most `(rows+3)^3` (`next_length`). `next2 X`, except for the last two rows: at most `2*(rows+4)^5`.

   New:

   > - `next X` is a list of at most `(rows+3)^3` tapes (`next_length`) that contains every lawful tape that agrees with `X` except for its last row (`mem_next`). `next2 X` has at most `2*(rows+4)^5` tapes (`next2_length`) and contains every lawful tape that agrees with `X` except for its last two rows (`mem_next2`).

4. `agents-2026-12-23/walk-bound/NOTE.md`

   Old:

   > - The tapes at which the navigator calls are different and lie in `next X` (`navC_list`). Those of the descent lie in `next2 X` (`near_state`, `dloopC_list`). At most one cut lies between two calls.

   New:

   > - The tapes at which the navigator calls are different and lie in `next X` (`navC_list` with `cone_lawful` and `mem_next`). Those at which the descent calls or takes a digit lie in `next2 X` (`near_state`, `dloopC_list`, with `cone_lawful` and `mem_next2`). At most one cut lies between two of them.
   >   `navC_list` and `dloopC_list` state this as: a list `ps` of different tapes of that kind, and at most `2*ps.length+2` steps.

5. `agents-2026-12-23/walk-bound/NOTE.md`

   Old:

   > 1. The search for the index of a call. The index is at most `rows` for the navigator (`pickT_le` [Lean]) and the budget `rows+2` is enough for the descent (`dstep_enough` [Lean]);

   New:

   > 1. The search for the index of a call. The navigator tries at most `rows+1` indices, also without a hit (definition of `pickQ`), and an index found is at most `rows` (`pickT_le` [Lean]); the budget `rows+2` is enough for a step of the descent (`dstep_enough` [Lean], hypotheses as for `dloopC_steps`);

6. `cross-root/LOG.md`

   Old:

   > and `dloop` makes at most `4*(rows+4)^5+2` steps if the target is a ranked tape `X` in the cone of the root and the oracle is one for its rank (`dloopC_steps`); so polynomial fuels are enough (`navQ_fuel`, `dloop_fuel`), where `tapeFuel` is exponential.

   New:

   > and `dloop` makes at most `4*(rows+4)^5+2` steps if the target is a ranked tape `X` in the cone of the root, the oracle is one for its rank and the state satisfies the invariant `Inv` of the descent (`dloopC_steps`; all of this holds where the reader calls it, `digC_steps`); so polynomial fuels are enough for every result that some fuel gives (`navQ_fuel`, `dloop_fuel`), where `tapeFuel` is exponential.

7. `cross-root/LOG.md`

   Old:

   > (`cone_lawful`, `lawful_narrow`), each fixed by the earlier rows and at most two references.

   New:

   > (`cone_lawful`, `lawful_narrow`), each fixed by its shape, its number, the earlier rows and at most two references (`row_mk`).

The two changes in LOG.md were committed together with an entry of another agent; the changes in the note are in the commit of this folder.

## 2. The classes and the leaves

All statements [Lean]. `TreeBase` (the blocks of the recursive class) is used as a parameter `K`; what it means in plain terms is section 2 of the exposition (`plain-terms`).

**`PlainClasses`.** `Further K U x` (the further blocks of `OrdK` with their ranks), `Composed B` (closure under x*y, x^y, x^x), `Over B S` (the closure properties of the joint class), `ClassP K`, `ClassK K`, `ClassC K`.

- `classP_iff : ClassP TreeBase P <-> OrdP P`, `classK_iff : ClassK TreeBase P <-> OrdK P`, `classC_iff : ClassC TreeBase P <-> OrdC P`.
- `further_iff : Further TreeBase U x <-> exists A, gapT U = some A and x = omega^(val A)`; `blocksP_iff`, `blocksC_iff` (the blocks are `BlkM`, `BlkC`); `class_order`.

**`PlainAnswers`.** Ranks are `PlainRank`, the rank as worded in section 1. No hypothesis is hidden: what is needed stands here.

- `classP_answer`: if `ClassP TreeBase P`, there are `t`, `N` with `valP k P = some t` for all `k >= N`, and `PlainRank P x <-> x = vl t`. `classP_right`: for every `P`, `k`: if `valP k P = some t`, then `P` is in the class and the same holds for `t`. `classP_compare`: the order of two answers is the order of the ranks.
- `classK_answer`: if `ClassK TreeBase P`, `P` has exactly one rank `x`, and for all large `k` the program `nameK` gives some name, which denotes `x` and nothing else. `classK_right`: every name given, on any tape for any `k`, is right. (It does not say that the tape is in the class.) `classK_compare`.
- `classC_rank`: a tape of the class has exactly one rank, and it is below `H`. `named_spec`: the name program of `OrdC` answers on `OrdK`, and every answer is right. `classC_compare_iff`: `cmpC tabS k P Q` answers for some `k` exactly if both tapes are named, both are in `OrdP`, or one is in `OrdP`, the other is named, and a tape that is both has its rank between theirs (equality allowed). `classC_compare`: every answer is right.
- `classP_search`, `classK_search`, `classC_search`: every yes and no is right on every tape for every `k`; on a valid tape with a rank there is an answer for all large `k`.

**`PlainRead`.** The two kinds of leaves that section 2 of the exposition did not define now have definitions by rules on rows, and these are in the exposition.

- `written_iff : Written 0 U <-> (describe (epsStep 5) (stem ++ U)).isSome`. The rules: the block of C; level n+1 is part of level n; P, the jump (n; P, Q), and a list of items, each either the same jump with a written block placed over its start, or one row that points to the start of an earlier item.
- `computed_iff : (exists n h r, Computed n h r U) <-> exists p : Src, (Tr.src p).rows = U and (Tr.src p).desc.isSome`. `computed_rank`: the rank of a computed block with position P and coefficient Q is the least value above p of F_0[p,q].
- `leaves_iff`: these two kinds and the assembled blocks whose rank is an epsilon number are exactly the blocks of leaves with a description.
- [computation] (`scratch/Kinds.lean`) The computed block for P = Q = C has 28 rows and is not read by `describe`; so the third kind is needed as a kind of its own.

**Not covered.**

- `OrdC`: names for every tape, a comparison for all pairs. `classC_compare_iff` is an exact domain, not a proof that this domain is everything.
- No bound for `k` in any of the searches.
- The rank of a written block is not given by a rule in words, only that it is the value of the description from `describe`. (Done since: `../plain-written/NOTE.md`.)
- `RestK` is not part of `OrdK` and is not defined. `OrdW` is left out as assigned.

## 3. Build and audit

Official build of the three modules: 6420 jobs, exit 0. 78 theorems audited (`scratch/Axioms.lean`), at most propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`.
Changes of `EXPOSITION.md` and `README.md` with old and new text: `scratch/fix2.py`.
