# Kernel recheck, round seven (23 December, 21:28 to 22:05)

Scope: the modules `RoadCrossRoot*`, `RoadFiniteProof*`, `RoadWeakBase*` in `lean/LogicUnity/CrossRepo/` added or changed since 5792576 (the state of round six). No module was changed.

## Result
- 179 modules had no current run: **all exit 0**, one at a time through `tools/bigrun.sh`, no stop for memory. Before the runs the hash of each source and of each compiled file was that of its build trace (`scratch/fresh-hash.log`: 179 modules, 0 differences), so nothing had to be built.
- 128 more have a run with exit 0 in the log of their lane, made after their last build; not repeated. The list with the log for each module: `scratch/coverage.txt`. Among them all modules of `disagree-plain` and `seen-seeds`, which finished during this round and ran `leanchecker` themselves.
- `--fresh` (everything under the module too, Mathlib and the toolchain included): `RoadCrossRootMainPlainJThm`, the proofs of `RoadCrossRootMainPlainJ`: **exit 0**, 505 s, 3792 MB. It has about 5270 modules under it, 610 of the project (`scratch/closure.py`, counted from the import lines).
- Failed: none.

## Open
- `disagree-mixed`, committed at 22:00 (ee022da), lane still running its own replay: `MainCoitMix{Kap,Lev,Lim,Rel,Two,Up}`, `MainPlainMix`, `MainPlainMixProof`.
- `MainOrdPar*`: not committed yet.
- Not in the scope and not looked at: 521 other files under `lean/` changed since 5792576 (`Dot*`, `Gemini*`, `Realize*`, `JointPins*` and others).

## The runs of this round
Names without `RoadCrossRoot`; each module with its own numbers in `scratch/run.log`.

| Modules | Number | Exit | Largest peak, MB |
|---|---|---|---|
| `MainMeasShe`: Def | 1 | 0 | 135 |
| `MainBenchShe`: Def, Full, Arith | 3 | 0 | 3292 |
| `MainMeasStr`: Copy, Name, Seq, Val | 4 | 0 | 3295 |
| `MainBenchStr`: Core, Tab | 2 | 0 | 3296 |
| `MainPlainJ`: (no suffix), Term, Meas, Cert, Rec, Form, Lev, Jump, Thm | 9 | 0 | 3237 |
| `MainPlainIter`: (no suffix), Unique, Level, Proof | 4 | 0 | 3235 |
| `MainPlainIdx`: (no suffix), Map, Level, Limit, Proof | 5 | 0 | 3237 |
| `MainBenchClax`: Def | 1 | 0 | 3308 |
| `MainMeasClax`: Real, Def | 2 | 0 | 3306 |
| `MainPlainMore`: Proof, Base, (no suffix) | 3 | 0 | 3233 |
| `RoadWeakBase`: Omega, Chain, Induct, Model | 4 | 0 | 2843 |
| `MainBenchClos`: Sub, Def | 2 | 0 | 3305 |
| `MainMeasClos`: Pat, Def | 2 | 0 | 3305 |
| `MainMeasOt`: Prog, Name, Pow | 3 | 0 | 3288 |
| `RoadFiniteProof`: Sec, AudOrder, AudNota, AudScope | 4 | 0 | 3922 |
| `MainBenchForget`: Exp, Iff, Def | 3 | 0 | 3306 |
| `MainBenchLab`: Name, Def | 2 | 0 | 3301 |
| `MainCoitCond`: Uniq, Unif, Elem, Col, Num, Rec | 6 | 0 | 3391 |
| `MainCoitDir`: Step, Theta, Iter, Img, Sem, Ud, Los, Name, Truth, Rel | 10 | 0 | 3225 |
| `MainMeasLab`: World, Prog, Min | 3 | 0 | 3297 |
| `MainPlainMeas`: Proof, Base, (no suffix) | 3 | 0 | 3213 |
| `MainMeasTerm`: Iter, Shift | 2 | 0 | 3230 |
| `MainBenchCont`: Tab, Def, Mov, Exp, Stage | 5 | 0 | 3617 |
| `MainMeasIn`: X, Col, Rec, Om, Mul, Low, Lev, Pat, Sys, Iter, Grid, Sum, Set | 13 | 0 | 3242 |
| `MainCoitKap`: Small, Level, Well, Inner, Name, Tree, Chain, Rec, Stage, Gap, Mark | 11 | 0 | 3210 |
| `MainCoitElem`: Fail, Enum, Cert, Refl, Los | 5 | 0 | 3209 |
| `MainCoitLim`: Measure, Ample, Slow, Pair | 4 | 0 | 3190 |
| `MainMeasBoth`: Pat, Bench, Fill, Gap | 4 | 0 | 3192 |
| `MainMeasCol`: Main, Rec, Set, Level, Iter, Name, Grid, Greedy | 8 | 0 | 3208 |
| `MainMeasMem`: Set, Iter, Undec, Free, Rep, Word | 6 | 0 | 3202 |
| `MainTrack`: PairStay, PairBlock, Pair, TwoMove, Two, ExtFive, ExtClass, Ext, ChainFamily, ChainValue, ChainDiagram, ChainMove, ExtOrd, ChainTypes, Chain, ResCore | 16 | 0 | 7075 |
| `MainStageThree`: Pat, Game, Iter, Ex, Lev | 5 | 0 | 3196 |
| `MainMeasExp`: Comp, Clo | 2 | 0 | 3190 |
| `MainCoitGame`: Wins, Ideal, Closed, Dist | 4 | 0 | 3197 |
| `MainBench`: OccFront, Occ, Mixed, SumLang, SumRec, Sum, Order, Zero, OccTab, Guard, Move, Def | 12 | 0 | 4071 |
| `MainCoitWeak`: (no suffix), Long, Def, Size | 4 | 0 | 3197 |
| `MainCoitLit`: Wf, Set | 2 | 0 | 3196 |

- 175 modules were added or changed and no log names a run for them (the logs of `two-kappas` and `condensation` do not name the modules, so these are repeated here); 4 had been compiled again after their run: `MainMeasExpClo`, `MainMeasExpComp`, `MainCoitLitSet`, `MainCoitLitWf`.
- The peak is read every 2 s; a run of a few seconds can have a higher one (values near 130 MB are of this kind).
- `leanchecker` without `--fresh` trusts the imports; axioms are accepted by it. What it shows and what not: `recheck/NOTE.md`, section 1.
