## 4. Imports that are not needed

The modules have 1389 imports. 258 are repeated: another import of the same module brings them anyway, so they cost nothing. 50 are not used: the module compiles the same constants from its other imports (the files `Main`, `MainStage` and `MainBench`, which mostly import, are not counted). The ten that bring the most with them:

| Module | Import that it does not need | Modules no longer loaded for it | of them in the project |
|---|---|---|---|
| `WqoGapCode` | `WqoGapSeq` | 2602 | 1 |
| `OpsHighTree` | `OpsLiftMain` | 158 | 158 |
| `OpsCall` | `OpsFundEx` | 147 | 147 |
| `OpsNote` | `Tool` | 89 | 89 |
| `PlainArithTerm` | `PlainMoreProof` | 82 | 82 |
| `OpsStretch` | `OpsUpper` | 52 | 52 |
| `ComposeRTerm` | `WalkNameQ` | 43 | 43 |
| `MainCoitPartGap` | `Mathlib.SetTheory.Cardinal.Regular` | 40 | 0 |
| `PureRows` | `PureTree` | 18 | 18 |
| `WqoMark` | `PureLow` | 16 | 16 |

Each of the ten was compiled once without the import, without an error. Nothing was changed: later modules may get something through these imports, so a change needs a build of all that rests on them.
