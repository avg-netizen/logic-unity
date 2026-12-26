# MIXED-MINIMA rows 11, 30 · the first crossing of 256
Target: Can one reduce all sixth-place failures whose fourth address lies below 256 to a single word at the fixed stem with variable fifth address, and use the intervening images of the crossing word to strengthen the obstruction to a least copy?
Idea: descend along the return chain while keeping the critical index above 4 until the first crossing at 4. Then analyse the forced images between 4 and 256 in the lifted columns, not just the endpoint. Component 3 of I-1.
Files: projects/logic-unity/lean/LogicUnity/CrossRepo/CodexMinima*.lean and projects/logic-unity/lanes/main/codex-2026-12-25/minima/
Status: DONE
Start: 2026-12-25 20:15 CST

Additional target, 20:24 CST. The lifted columns overlap on the last seven addresses. Iterate their bounds through that overlap and test transfer to longer Mixed copies. Same files, same residual.

Additional target, 21:01 CST. Characterize failure of leastness after a legal move by a one-unit drop witnessed on one new row of that move. Apply this to obtain the exact residual beyond the five seed tests. Same files.

Closed 21:05 CST. Three targeted Lean checks passed, all printed theorem axioms standard. CodexMinimaTransfer.mixed_least_iff gives the exact residual after the five seed tests, one-unit drops at new positions of moves. dropCheck verifies finite proposals, front_nine transfers positive minimal fronts over the canonical stem. CodexMinimaCrossing proves strict tower overshoot, rigid low-cost stems and forced intervening images. CodexMinimaNested proves overlapping column costs for all Mixed charts. All five seed tests and NoMoveDrop remain open. Details and check logs in the stated minima folder, NOTE.md.
