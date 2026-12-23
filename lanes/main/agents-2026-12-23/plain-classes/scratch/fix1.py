import json
W='agents-2026-12-23/walk-bound/NOTE.md'; L='cross-root/LOG.md'
ed=[
(W,"`totalW` adds one unit per row for the search for the root (`rootG`, whose fuel is the number of rows); that search has no counter of its own.",
"`totalW` adds one unit per row of `stem++U` for the search for the root (`rootG`, whose fuel is that number of rows); that search has no counter of its own.\nThe hypotheses of `dloopC_steps` (cone, rank, oracle, `Inv`) hold at every call of the descent by the reader: `digC_steps` [Lean] proves its bound from `endF n P = some i` alone, and `pathW` calls the descent only then. So `totalW_calls` has no hypothesis."),
(W,"- A real completion happens in one case only (`step_KF`): a row `K b` directly after a row `F` at `b`. It gives one row `S` and one row `V`. On all other transient rows completion does nothing.",
"- A real completion happens in one case only: a row `K b` directly after a row `F` at `b`. It gives one row `S` and one row `V`. On all other transient rows completion does nothing.\n  For last rows `F`, `S`, `V` this is the statement of `step_F`, `step_S`, `step_V` (`copied` and `M` give the same tape). For a last row `K` it is in the proofs of `step_K` and `step_KF`; their statements say only that both results exist and that the completed tape is lawful."),
(W,"- `next X` lists the tapes that agree with `X` except for their last row: at most `(rows+3)^3` (`next_length`). `next2 X`, except for the last two rows: at most `2*(rows+4)^5`.",
"- `next X` is a list of at most `(rows+3)^3` tapes (`next_length`) that contains every lawful tape that agrees with `X` except for its last row (`mem_next`). `next2 X` has at most `2*(rows+4)^5` tapes (`next2_length`) and contains every lawful tape that agrees with `X` except for its last two rows (`mem_next2`)."),
(W,"- The tapes at which the navigator calls are different and lie in `next X` (`navC_list`). Those of the descent lie in `next2 X` (`near_state`, `dloopC_list`). At most one cut lies between two calls.",
"- The tapes at which the navigator calls are different and lie in `next X` (`navC_list` with `cone_lawful` and `mem_next`). Those at which the descent calls or takes a digit lie in `next2 X` (`near_state`, `dloopC_list`, with `cone_lawful` and `mem_next2`). At most one cut lies between two of them.\n  `navC_list` and `dloopC_list` state this as: a list `ps` of different tapes of that kind, and at most `2*ps.length+2` steps."),
(W,"1. The search for the index of a call. The index is at most `rows` for the navigator (`pickT_le` [Lean]) and the budget `rows+2` is enough for the descent (`dstep_enough` [Lean]);",
"1. The search for the index of a call. The navigator tries at most `rows+1` indices, also without a hit (definition of `pickQ`), and an index found is at most `rows` (`pickT_le` [Lean]); the budget `rows+2` is enough for a step of the descent (`dstep_enough` [Lean], hypotheses as for `dloopC_steps`);"),
(L,"and `dloop` makes at most `4*(rows+4)^5+2` steps if the target is a ranked tape `X` in the cone of the root and the oracle is one for its rank (`dloopC_steps`); so polynomial fuels are enough (`navQ_fuel`, `dloop_fuel`), where `tapeFuel` is exponential.",
"and `dloop` makes at most `4*(rows+4)^5+2` steps if the target is a ranked tape `X` in the cone of the root, the oracle is one for its rank and the state satisfies the invariant `Inv` of the descent (`dloopC_steps`; all of this holds where the reader calls it, `digC_steps`); so polynomial fuels are enough for every result that some fuel gives (`navQ_fuel`, `dloop_fuel`), where `tapeFuel` is exponential."),
(L,"(`cone_lawful`, `lawful_narrow`), each fixed by the earlier rows and at most two references.",
"(`cone_lawful`, `lawful_narrow`), each fixed by its shape, its number, the earlier rows and at most two references (`row_mk`)."),
]
for f,a,b in ed:
    s=open(f).read(); assert s.count(a)==1,(f,a[:50],s.count(a)); open(f,'w').write(s.replace(a,b))
json.dump(ed,open('agents-2026-12-23/plain-classes/scratch/fix1.json','w'),indent=1)
