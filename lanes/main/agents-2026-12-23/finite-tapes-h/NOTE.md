# The finite form of covering for tapes against the finite form of Kruskal's theorem for terms with h

Lane `finite-tapes-h`, 24 December 2026. Grades: [Lean], [hand], [draft] (written, never passed by Lean). No second reader.

**State.** One direction is proved. The other one, "`fouSent ⟹ flmArSent` is not derivable", is **not proved yet**: its last two modules are drafts, stopped at 21:22 because the machine ran out of memory.

## What the two sentences say

- `flmArSent` (`Fnl.Flm`): for every k there is n such that among any n **recognized** tapes, the i-th with at most k + i rows, an earlier one is covered by a later one. It belongs to `covSent` (all recognized tapes), so to `ntSent` (terms over c, g, h, k, f with labels), and not to `covcSent` or `ndSent` (canonical tapes).
- `fouSent`: the same for the terms over c, g, h, f and embedding, with k + i symbols. It belongs to `foSent`.

## Proved [Lean]

1. RCA₀ derives `flmArSent ⟹ fouSent` (`FinTap.flm_fou_prv`), and so `flmArSent ⟹ fouSent ⟹ ftmSent` (`tape_chain`).
2. ACA₀ with induction for all formulas derives `flmArSent` from none of `ftmSent`, `fndSent`, `gfSent`, `ndSent` (`tape_sep`, `tape_sep_inf`); the first two also for `ffmArSent` (`tape_sep_ffm`) and over Peano arithmetic (`tape_sep_pa`).
3. In every model of RCA₀: `Sml`, the finite form for descents in M_ℓ (member i with at most k + i symbols), implies that S with transfinite induction along M derives no contradiction (`Ftp.Tib.sep_con`, module `FinTapUp`). Built; its `#print axioms` was not run by itself.
4. In every model of RCA₀: with `Flm`, each function with n values in `Nt`, the tape of the i-th with at most 2^(k^(i+1)) rows, has a good pair (`pad_slow`).
5. In every model of RCA₀: there is a map `Qn` from M_ℓ to the terms in `Nt`, and if Qn u is embedded in Qn v, then u ≤ v (`Qn_refl`).

Items 1, 2, 4, 5: axioms propext, Classical.choice, Quot.sound. All by official single builds; no kernel replay, no full build.

## Draft, not checked by Lean

- `draft/RoadWeakBaseFinTapSize.lean`, `rows_Qn`: for each k there is k' such that the tape of Qn u has at most 2^(k'^(i+1)) rows if u has at most k + i symbols. The bounds were worked out by hand: Qn u has at most 1024·2^(400·|u|) nodes, and the source of a term with w nodes has at most 2^(4(w+1)²) rows. **This is the missing link.** The one build that reached this file was stopped before it gave a result, so errors are to be expected.
- `draft/RoadWeakBaseFinTapMain.lean`: the sentence `smlSent`; RCA₀ derives `smlSent ⟹ tcPi1` and, with `rows_Qn`, `flmArSent ⟹ smlSent`; then ACA₀ with induction for all formulas would derive neither `fouSent ⟹ smlSent` nor `fouSent ⟹ flmArSent`. The first of these two does not need `rows_Qn`. Never compiled.

## Next steps

1. When Lean may run again: move both drafts to `lean/LogicUnity/CrossRepo/`, build `RoadWeakBaseFinTapSize`, repair.
2. Build `RoadWeakBaseFinTapMain`, read its axiom lines (they also cover item 3).
3. Only then put the second direction on the pages.

## Not covered

No exact strength of `flmArSent`; no comparison with a finite form for canonical tapes under covering.

## Files

`scratch/mk.py`, `desc.py`, `slow.py` make the modules `Sum … Up`, `Desc`, `Pad` from those of `finite-separation` and `FinTapMap`. Build logs `build1.log` to `build7.log` are not committed; 3, 5, 6 end with errors that were repaired later, 7 was stopped.
