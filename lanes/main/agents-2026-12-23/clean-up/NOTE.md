# clean-up: name clashes, docstrings, one import of all our modules

24 December 2026, Claude (Opus 5.6), subagent. The modules: all files `Road*.lean` that our commits added from 22 December 20:00 on (`scratch/mods.txt`), 1397 modules, 395075 lines. 66 of them are from the evening of 22 December. No statement and no proof was changed.

## 1. Weak or left, first

1. **Four theorems still exist twice, with the same name and the same statement** in two modules: `WeakBase.pair_mono` (`FinBound`, `CltDat`), `WeakBase.one_le_of` (`FinCanon`, `CltReal`), `Gen.slot4` (`UniqPat`, `WqoForm`), `MainCoitPart.kap_lim` (`CoitCrdCard`, `MeasInSet`). Lean accepts this, so they are left.
2. The search for wrong names in comments has limits, see section 3.
3. The kernel replay was not repeated after the renaming; the official build was.
4. `All.lean` and `Scan.lean` need 6 to 10 GB, most of it mapped files; they were run through `bigrun.sh`.
5. One log of mine was first written to the root of the repository by mistake and is moved to `scratch/build2.log`.

## 2. Clashes

`scratch/Scan.lean` reads the compiled files of the 1397 modules and of all that they import (17748 with mathlib, 931454 constants) and lists each name that two modules declare. It uses the rule of Lean's import: two theorems with the same name *and* the same statement are allowed. Found: 14 names in 13 pairs of modules, all on both sides ours; with mathlib or another agent's module there is none.

| Old name | Renamed in | New name | The other one, unchanged |
|---|---|---|---|
| `WeakBase.tl` (theorem) | `ClosName`, used in 16 more modules | `tl_iff` | `FinTree` |
| `WeakBase.real` | `CltReal`, `CltDat` | `clt_real` | `FinCanon` |
| `WeakBase.mv` | `ClosLeast` | `mrkVal` | `FinCmp` |
| `WeakBase.Std.ev` | `TapStdParse` | `evc` | `NamStd` |
| `WeakBase.emb_ex` | `OccUp`, `HndNam` | `occ_emb_ex` | `FinTree` |
| `MainCoitPart.exists_level` | `CoitWeak` | `exists_level_ample` | `CoitCtbCol` |
| `MainCoitPart.kap_big` | `MeasMemIter` | `iter_kap_big` | `CoitCtbDef` |
| `MainCoitPart.lev_sep` | `MeasMemIter`, `MeasMemSet` | `iter_lev_sep` | `CoitCtbNorm` |
| `MainBench.FPat` and its instance | `BenchFinDef`, `LabName`, `ForgetExp`, `FinConst` | `FinPat` | `BenchFrlDef` |
| `MainBench.om` | `BenchPclSub` | `ptOm` | `BenchMove` |
| `MainBench.pos` | `BenchClosSub` | `posIn` | `MeasColName` |
| `MainBench.two` | `BenchForgetIff` | `twoLev` | `BenchOccTab` |
| `PlainMeas.Family` | `PlainIdxLimit` | `LimFamily` | `CoitMnyPlain` |
| `MainCoitPart.Stg.two_kappas` | `CoitKapStage` | `stage_two_kappas` | `PlainMeas.two_kappas` |

The last pair was no clash for Lean, as the full names differ; it was ambiguous where both namespaces are open. The pages name only `PlainMeas.two_kappas`. No page, ROADMAP.md or DETAILS names one of the old names. Changed print or check files: `audit-combined-22/scratch/AudRet.lean`, `audit-models/scratch/St.lean`, `clos-models-2/scratch/Ax.lean`, `level-example/scratch/Ax.lean`, `names-forgotten/scratch/Ax.lean`, `two-kappas/scratch/AxL.lean`. Notes of finished lanes and authors' copies of modules in `scratch` folders keep the old names; this table is the key.

## 3. Docstrings

`scratch/names_in_comments.py` lists the names in backquotes, in the comments of the modules, that no constant, no word of the code and no module has. 71 of them, in 65 modules, were wrong and are corrected; in addition the text at `sat_ktlY`, which said "for the printed embedding". 17 are left, because they are right: names in modules that ours do not import, a module with a theorem, a tactic, or no names (`m²`). Most were names from a plan that the theorem did not get in the end. For these the text said more than a name, and was changed:

- `RoadMixedDseDia`: it said that the level of complete diagrams meets `Lies` (`dia_lies`). No theorem says this; the claim is removed.
- `FastTape`: "the raw step keeps lawful tapes lawful" is proved in `FastMove` (`step_lawful`), not there.
- `LeafAsk`: "`leafF` returns whenever `leafZ n` does" has no theorem of its own; now the three cases that are proved.
- `RoadMixedRowsMap`: `map_iff` is for forests with one root labelled `n`, not for all without a direct label at the root.
- `ToolWide`: when the normal term is missing is read from the definition; no theorem says it.
- `MeasSumOrder`: for < no theorem is named; for + it is `add_mem`.
- `FnfPow`: `lt_pw` is t + 1 ≤ M^t for M ≥ 2.
- `MixRead`, `WqoComp`, `CoitDisForm`, `CoitGameIdeal`, `MeasFrlMaps`, `MeasFinPat`: the theorem is in another module, which is now named.

Not found by this search: a wrong name that some other constant happens to have, and a wrong sentence without a name.

## 4. Checks

- **Build:** the official build of all 1397 modules in one call: exit 0, 15494 jobs, largest process 4.6 GB. The 115 modules of other agents (`Dot*`, `Gemini*`) that import a changed module: exit 0, 6834 jobs. None of them uses a renamed name; none was edited.
- **One import:** `scratch/All.lean` imports all 1397 modules in one file, no groups needed: exit 0. `Scan.lean` after the renaming: 0 clashes.
- **Axioms:** `All.lean` follows every constant of the 1397 modules (97314) through types and values to the end (180120 constants, 17748 modules imported), without use of stored lists. Reached: `propext`, `Quot.sound`, `Classical.choice`, nothing else; so no `sorry` and no `native_decide`. The texts contain neither word, and no `axiom`, `unsafe` or `implemented_by`.
- **Only comments:** for the 66 modules of section 3 the text without comments is the same as before (compared by a script). The renamed ones are 35 other modules; there only the names changed.
- The six print and check files run: exit 0.

## 5. Suggested text

**lanes/main/weak-base/EXPOSITION.md**, line 5. Old: `because the modules of the two groups use some names twice and cannot be imported together.` New: `because until 24 December the modules of the two groups used some names twice; now all can be imported together.`

## Addition (main thread)

Kernel replay of the 35 renamed modules after the renaming: exit 0 for all (`scratch/replay-renamed.log`).
