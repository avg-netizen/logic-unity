# WITNESSES F — original selection over minimal charts
Status: DONE
Start: 2026-12-25 20:11 CST
Target: rows 2, 8, 27. Seek a proof, counterexample or sharper criterion for the original deterministic solver at actual arbitrary suitable steps, starting from the general row-record law and numerical comparisons. Components 2, 3, 6, 12.
Files: projects/logic-unity/lean/LogicUnity/CrossRepo/CodexForward*.lean, lanes/main/codex-2026-12-25/forward/.
20:34 CST. Also check the d = 4 raised bound independently of q by retaining the gap at the start of the columns. The 11:45 wider all-d claim is marked ABANDONED, no active overlapping target seen. Same files.
20:37 CST. Extend the relative crossing law to d = 8 using the second pin, then to arbitrary return intervals. Same files.
21:07 CST. Generalize the d = 16 solver comparison at n = 4d to all d by descending along aligned dyadic subintervals. Same files.
21:27 CST. General law reached. Extend the comparison through n ≤ 8d where possible, and tighten the unrestricted boundary via reverse exponent propagation. Same files.
21:38 CST. CodexForwardCounter proves ¬ DyadicTests.Universal H under H : Leveled, Lean-checked, by the first live offset. Extend to arbitrarily many consecutive bad heights and explicit domination on the real solver, then finish documentation. Same files.
21:47 CST. DONE. CodexForwardCounter.lean, Raised.not_universal (H : Leveled) : ¬ DyadicTests.Universal H. CodexForwardStreak.lean gives arbitrarily long runs of failures from least inputs, with strictly smaller least targets. CodexForwardGreatest.lean proves the greatest fitting numeral always yields the least target in this family. Both the imported and source-only Lean checks produced identical output, all 39 axiom reports standard. See projects/logic-unity/lanes/main/codex-2026-12-25/forward/{NOTE.md,Check.lean,Check.log,concat.py}. Claim released.
