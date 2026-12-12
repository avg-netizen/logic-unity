Read `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/RULES.md` first and follow it.

# Task: import the December openai/math snapshot into the local mirror and file two candidate answers

You are in `/home/other/storage/projects/palace2/projects`.

Part 1, mirror import. `inverse/inquiries_external/openai-math/` mirrors https://github.com/openai/math. Its tracked copy `upstream/` is at commit `1581d4cb` (October 12). A fresh clone at `0a7d702b` (December 12) is already at `updates/2026-12-12/upstream`, with a refresh list in `updates/2026-12-12/README.md`. Read the mirror's `README.md` and `updates/2026-10-17/README.md` to learn how a dated refresh is done here (which scripts, which outputs), then do the same for 2026-12-12 using the existing clone; no network. Two limits: do not run any step that calls a paid embedding or model API (skip it and say so), and do not overwrite `upstream/` unless the documented procedure does exactly that.

Part 2, two candidate answers. An earlier session found two questions in the owner's question catalogue recorded as conditional on Schanuel's conjecture, which family 382 of the new snapshot claims (complex Schanuel has a Lean statement upstream, marked unchecked; decidability of the real exponential field is a manuscript corollary, not in Lean):
- Q988, in `open-problems-catalog/problems/mathematics/logic-foundations-set-theory-part-1.md`: "Does satisfiability remain decidable after adjoining real exp(t)=e^t to L_poly?"
- Q603, in `open-problems-catalog/problems/computer_science_ai/theory-of-computation-algorithms-part-1.md`: big-O for weighted automata on bounded languages, "Known decidability assumes Schanuel's conjecture".
For each: read the question and its recorded source context in `thesis-catalog` (find it by the Q number with Grep), check that the conditional result really reduces the question to the upstream claim (for Q988: to decidability of the real exponential field; for Q603: to complex Schanuel, and whether the conditional theorem covers the stated generality), and say so precisely, including any gap.

Then file each as a candidate answer in the way this workspace already records openai/math matches. `projects/open-problems-catalog/` is a generated public repository: never edit it and never run its exporter. The source of truth is `projects/thesis-catalog/`; look at how the October import recorded candidate answers (`inverse/inquiries_external/openai-math/VAULT-CONNECTIONS.md` and the files it links under `thesis-catalog/`) and add records for Q988 and Q603 in the same form and place, marked as candidate answers conditional on family 382 at commit `0a7d702b`, upstream review status "unchecked". If the reduction for a question does not hold up, record that instead and do not file it as an answer.

Stop rule: stop after part 2. Write REPORT.md in `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/T2-import/`: what the import did and skipped, the two verdicts with the exact files you changed, and anything the owner must decide.

You may write only in `inverse/inquiries_external/openai-math/` (as the documented refresh requires), in `thesis-catalog/` (only the candidate-answer records), and in that session directory.
