Also: the NOTE of `unique-reading` says that `Rw` has no normal-form function in Lean; `WqoCanon` has one since 01:33 (`canon`, `Rw_canon`).

Proposed sentence for `42f3a53`: **Canonical form of word forms [Lean; `RoadCrossRootWqoCanon`]:** `Co.canon` is a program, two forms are joined by the three rules iff their canonical
forms are equal (`Rw_canon`), so `Co.Rw` is decidable, and two words with amounts have the same rows at a slot above 4 iff the canonical forms are equal (`reading_canon`).

## (c) Axioms and sources

- `scratch/Audit{Bases,Wqo,Leaf,Uniq,Pure}.lean`, run with `scratch/checklib.sh`: as `tools/check.sh`, but `LogicUnity` is read from the official build. All `.olean` files used for
  the 73 modules are newer than their sources.
- Every declaration of 85 modules (the 73 new ones and `WalkRun`, `WalkExec`, `WalkHalt`, `WalkNormal`, `WalkNormalRun`, `WalkLimitRun`, `WalkNameRun`, `WalkParseRun`, `WalkNameQRun`,
  `WalkAllRun`, `DigitsRun`, `ComposeRRun`) was followed through all constants it uses: 8126 declarations, and the only axioms reached are `propext`, `Classical.choice`,
  `Quot.sound`. No module declares an axiom.
- `#print axioms` for 382 cited names and the 24 names of `claims-audit/scratch/audit-skipped.txt`: 406 lists, 352 with the three axioms, 33 with one or two of them, 21 with none.
- `sorry`, `native_decide`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern` do not occur as words in the `Bases`, `Wqo`, `Leaf`, `Uniq`, `Pure` and `Walk` modules.
- **Name clashes.** These pairs of modules cannot be imported together, since both declare the name: `LeafAsk` and `PureTape` (`Ends`), `LeafAsk` and `WqoForm` (`Ext`), `LeafJoin` and
  `WqoTapeEx` (`lowT`), `PureWord` and `WqoRead` (`inc_san`), `PureRows` and `WqoMark` (`St`), `PureHole` and `WqoMark` (`node_mem`). Each was tried. No published theorem is affected, but a file that
  uses, for example, `cmpL` and `enough_iff` together does not compile. The remedy is a namespace in one of the two; I changed nothing.
