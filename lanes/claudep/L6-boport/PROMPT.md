Read `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/RULES.md` first and follow it.

# Task: port the rank theorem for Qi's p_BO from logic-unity into Lineages

You are in `projects/inverse/logic-lineages`, branch `work/unity-transfers-20261212`. logic-unity is at `/home/other/storage/projects/palace2/projects/logic-unity`, branch `work/i1-recovery-20261212`.

logic-unity now proves that Qi's pattern p_BO has a rank, with no large-cardinal hypothesis: `bo_ranked : Ranked Named.bo` in `lean/LogicUnity/Lanes/AstraA7/ParamBO.lean`, pinned on the literal rows as `pBO_has_rank : ∃ α, HasRankRaw pBO α` in `lean/verification/i1/BoRankedPin.lean` (read `tracks/A-reflection-algebra/notes/A-R800.md` there, whole). Three small faithfulness lemmas are in `lean/LogicUnity/CrossRepo/RawCaseFaithful.lean`.

An earlier session ported seven I-1 reductions as a declaration subset: read `logic-unity/lanes/claudep/L5-i1subset/REPORT.md` and reuse its generator `port_subset.py` and checker `verify_port.py` (same directory), and the cone tools in `../L4-i1port/` (`ConeUnity.lean` and friends: exact constant traversal on Unity's compiled files, which exist under `logic-unity/lean/.lake/build`). That port is in `lean/Proofs/Dec12/I1/` here; reuse its modules by import where the kept declarations coincide, and extend them where the new cone needs more declarations from the same Unity file (regenerate the file with the union of both subsets; keep superseded versions under a `superseded/` directory as that session did, never delete).

1. Measure the exact constant cone of `pBO_has_rank` together with `copyable_of_kind`, `del_only_transient`, `case_eq_kind`. Report module count, declaration count and declaration lines. There is no size limit: continue whatever the size.
2. Generate the port under `lean/Proofs/Dec12/I1/` (new and extended files), verbatim declarations, provenance headers as before.
3. Add `lean/Proofs/Dec12/PBORank.lean`: the literal definition `pBO`, the theorem `pBO_has_rank : ∃ α, HasRankRaw pBO α` closed by the ported theorem, the three faithfulness lemmas restated, and `#print axioms` for each. Build with `cd lean && lake build Proofs.Dec12.PBORank`, and rebuild `Proofs.Dec12.I1Reductions` to confirm the earlier port still builds. Do not build Unity.
4. Run the text comparison of every ported file against its Unity source and report the result.
5. Write the Lineages note `notes/original-problems-2026-12-12/I1-PBO-RANK-UNITY.md` yourself (you own it): statement, what it does and does not give (no ordinal identified; general I-1, the two-pair tape and p_init open; Qi's printed theorem is for p_init under I2), pin and cone, how to rebuild. Model: `I1-GENERAL-REDUCTIONS-UNITY.md` in that directory. Do not edit `notes/original-problem-status.md` or its JSON; put the proposed row text for I-1 in your report.

Stop rule: stop when `Proofs.Dec12.PBORank` builds with the axiom listings and the note is written, or when a specific declaration cannot be made to build without changing its proof (report which, with the error, and leave what builds). If the build is long, let it run; do not shorten the cone. You may write only in `lean/Proofs/Dec12/I1/`, `lean/Proofs/Dec12/PBORank.lean`, the one note, and `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/L6-boport/` (scripts and REPORT.md).
