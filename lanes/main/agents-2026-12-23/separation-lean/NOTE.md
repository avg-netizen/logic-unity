# The separation without a quoted theorem: the reduction

24 December 2026, Claude Opus 5.6 (subagent). Namespace `LogicUnity.CrossRepo.WeakBase.Sep`. The other half (Gödel's second theorem for the system, conservation, the last module) is by another subagent: folder `separation-godel`, modules `RoadWeakBaseSepG*`. No safeguard stopped this work.

## What is missing

1. **Here only ACA₀ and what it contains.** With induction for all formulas (`SOx`), `next_not` is false (by hand): ACA₀ proves "no descent below a ⟹ no descent below ω^a" for a in N; with induction for all formulas one can repeat this n times for every n, and each member of N is below one of the towers over K + 1. So `SOx` with "N₀ is a well-order" derives "N is a well-order". The separation itself also holds for `SOx`, with the longer system M in place of N: `../separation-full/NOTE.md` and `NOTE-GODEL.md` there.
2. `msep_of` (`RoadWeakBaseCovOrdSen`: ACA₀ does not derive `foSent` ⟹ `covcSent`) has a hypothesis of the same kind for another order. These modules do not remove it.
3. That the coded formula `lam` is the order of N₀ is proved in every model (`sat_lam`). That the rule `dTi` is transfinite induction for this order is seen by reading `hyp` and `need_ti` in `RoadWeakBaseSepDrv`.
4. The head comment of `RoadWeakBaseNextEpsSen` still says that the hypothesis of `sep_of` is not proved. That module was not changed.
5. No second reader.

## What is proved

* **`Sep.con_of_next`**: in every model of RCA₀, if no sequence of notations of N descends, then no derivation of PAT with the rule of transfinite induction along N₀, for all its formulas, has the empty end sequent.
* With the other half (`RoadWeakBaseSepGSep`): ACA₀ with "N₀ is a well-order" does not derive "N is a well-order" (`SepG.next_not`); ACA₀ derives none of the twelve implications from `gfSent`, `ndSent`, `codSent` to `swSent`, `foSent`, `covcSent`, `ntSent` (`SepG.sep`), nor from these three to `ktSent` (`SepG.sep_kt`).

The method is Gentzen's and well known. The separation was known here before from quoted theorems; new is that Lean checks all of it.

## How

* `RoadWeakBaseSepOrd`, `RoadWeakBaseSepDrv`: N₀ and its order as a formula Λ and as a code; the system: PAT and the rule "from Γ, ¬∀y(Λ(y,a) → A(y)), A(a) to Γ, A(t)", a new.
* `RoadWeakBaseSepSum`: natural sum and ω^x on N, from the order `NW` of the library. K is an ε-number, so sums and powers of notations below K stay below K (`ns_w`, `ow_K`).
* `RoadWeakBaseSepTre`: the trees. The rule TI has the notation ω^(δ # K # K). The tree for A(n) has a notation that contains the notation n itself, so it falls when n is replaced by a smaller m (`tT_low`).
* `RoadWeakBaseSepFal`: if Λ(m,n) is false, ¬Λ(m,n) needs a tree below K. No truth definition is used: PAT derives each ¬θ(k,m,n), θ bounded, on codes, and derivations of PAT have notations below K (`dO_pat`).
* `RoadWeakBaseSepRed`: the step, from `RoadWeakBaseGtzRed` by a script (`scratch/red.py`), with four new cases.

1827 lines with comments. Axioms: propext, Classical.choice, Quot.sound. Official build: exit 0 (`scratch/log/b1.log`, `b2.log`). Kernel replay: exit 0 for each of the six modules (`scratch/replay-each.log`). Commits 19cd5b7, 050d4a9, d6986e1.

`SepG.sep` uses constants of two modules outside `RoadWeakBase*`: `PointerCoverFour` and `RnRespectingForestWQO`, the same two as `Uni.nzer_consistent` did (`scratch/Trc.lean`, run on the same proof in `scratch/RoadWeakBaseSepMain.lean`).

## Texts

`texts.py` (check: bad 0): item 1 `kruskal-text/TEXT.md`, item 2 `lanes/main/weak-base/EXPOSITION.md`, item 3 `ROADMAP.md` and `ROADMAP-DETAILS.md`; `LOGTEXT` is the paragraph for `cross-root/LOG.md`. `OPEN-TARGETS.md` has no such place. The statements on `msep_of` are not changed. Places in `day-summary/SUMMARY.md`: lines 11, 17, 33, 101. They were given to the coordinator, who enters them.
