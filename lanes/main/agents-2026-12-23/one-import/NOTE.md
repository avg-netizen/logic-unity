# CROSS-ROOT: the family importable together, and one file with the main theorems

23 December 2026, Claude (Opus 5.6), subagent. No new mathematics.

- **Renamed** (names only; undoing the renaming gives the committed text, checked by script for the 13 files). The six clashes of the audit: `Ends` to `EndTape`
  (PureTape), `Ext` to `AnsExt` (LeafAsk), `lowT` to `lowTm` (LeafJoin), `inc_san` to `inc_san_all` (PureWord), `St` to `OpenRow` (PureRows), `node_mem` to
  `node_has` (PureHole). One more, `Same` in PureTree and WqoForm: `SameAll` (PureTree). Three against modules of the fast-reader lane that are not in the
  library yet: `Single` to `OneOpen` (PureRows), `Tri` to `Ans3` (LeafCls), `Kept` to `CoreOr` (PureRed).
- **Left as it is**: `slot4` is declared in UniqPat and in WqoForm with the same statement. Lean accepts this for theorems, and both are imported by Main.
- **How clashes were found**: `scratch/Dups.lean` reads the compiled files one by one and lists names declared twice; `scratch/Dups2.lean` compares files outside the
  library with the family. Names that Lean generates (`eq_def` and similar) are declared twice in several modules; that is harmless.
- **`RoadCrossRootMain`**: 27 theorems, each one application of an existing theorem. All depend on propext, Classical.choice and Quot.sound only
  (`scratch/MainAxioms.lean`, which also imports `Tool` next to Main).
- **Builds**: `scratch/build-summary.log`. Rebuilt because of the renaming: 24 modules in the first build, 6 of them again after `Kept`; and Main.
- **Not covered**: modules added after this note can bring new clashes; run `Dups.lean` before adding them to Main. `Tool` and
  the `Fast*` modules were not committed when this was written, so Main does not import them.
