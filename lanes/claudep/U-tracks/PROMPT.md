Read `lanes/claudep/RULES.md` first and follow it.

# Task: close one open item in Unity's older programmes

You are in `projects/logic-unity`. Today's work is all on general I-1 (Track A, Qi's Laver patterns) and is owned by other agents: do not work on it. Your ground is the older programmes: Track C (Collatz: `tracks/C-collatz`), Track B (finite reflection, parked: `tracks/B-finite-reflection`), Track D (closed), and the parts of Track A before the I-1 pass.

Read only, to choose: the last 120 lines of `tracks/C-collatz/PROGRAMME.md`, the last 60 lines of `tracks/B-finite-reflection/PROGRAMME.md`, and in `CONJECTURES.md` the entries with ids starting `LU-C-` and `LU-B-` that are still marked open (grep for them; do not read the whole file). Then pick ONE item that you judge closable in a single session by a Lean theorem or by an explicit counterexample, and do it. Prefer Track C; the state there on 2026-12-10 was: real dimension ≤ 3 closed, dimension 4 reduced to a residual family (under `ExactLeading`, the single rank signature 33333 with rank(FC)=2 or rank(TA)=2; see `lanes/astra/C-dim4/REPORT.md` and `lean/LogicUnity/Lanes/AstraC3/`), bit-moment certificates of degree 4 and 5 kernel-checked.

Work rules for this task:
- New Lean goes in `lean/LogicUnity/Lanes/FableC1/` (create it); scripts and notes in `lanes/claudep/U-tracks/`. Do not edit existing files.
- Reuse existing lemmas; find them with Grep, not by reading directories.
- If after choosing you find the item is not closable, do not switch repeatedly: write down the exact obstacle (a statement, with the witness or the failing lemma) and stop.

Stop rule: stop after the first result that compiles (or the first exact obstacle). Write `lanes/claudep/U-tracks/REPORT.md`: which item, exact Lean statement(s), build command and axioms, what it changes in `CONJECTURES.md` (text for the parent to apply), and the single next step.
