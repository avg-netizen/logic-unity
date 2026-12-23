# Check of `gap_thm` by the main thread (23 December 2026)

`scratch/Mine.lean`: the statement written out from mathlib notions only (`plain`), proved from `WqoGap.gap_thm` against the official build; axioms of `plain`, `names_wqo`, `gs_wq`:
propext, Classical.choice, Quot.sound. `leanchecker` on the modules `RoadCrossRootWqoGap{Seq,Code,Der,Nest,Top,Map,Cone}` (imports trusted): exit 0.
Not done: reading the proof line by line; a comparison with the paper of Kříž.
