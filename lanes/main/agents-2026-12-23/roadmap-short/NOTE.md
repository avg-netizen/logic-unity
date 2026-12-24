# roadmap-short: a short ROADMAP and its details file

23 December 2026. Base: `ROADMAP.md` at commit **2a0d7d6** (23:14 CST, with the corrections of `audit-front`). `ROADMAP.md` was not edited. No new mathematics.

- `ROADMAP-draft.md`: the short version, about 21 KB (old file: 98 KB).
- `DETAILS-draft.md`: everything else, unchanged and in the old order. Planned place: `ROADMAP-DETAILS.md` in the root of the repository; the links in both files are written for the root.
- `scratch/details.py`, `draft.py` (with `draft.src.md`): make the two files from a copy of `ROADMAP.md`. `scratch/check.py`: the check. For a newer commit:
  `git show <commit>:ROADMAP.md > R.md; python3 details.py R.md ../DETAILS-draft.md <commit>; python3 draft.py R.md ../ROADMAP-draft.md; python3 check.py R.md ../ROADMAP-draft.md ../DETAILS-draft.md` (in `scratch/`). New results then still have to be put into `draft.src.md` by hand.
- `../../stage-3/EXPOSITION.md`, `STATE.md`: results since 22:00 added (`scratch/page.py`).

## Uncertain

1. **The short sentences are mine.** The check shows that nothing is lost. It does not show that a short sentence is not stronger than the long one. I compared them with the old text, and for stage 3 with the Lean statements; no second reader.
2. **FINITE PROOF.** The old row says "done" for the paper proof and also that it is complete only after an independent audit; decision 9 asks for an independent reader. All readers were sessions of one model. The draft says that the proof covers the whole chain, and names the condition.
3. **`mrp`.** The question to the user stands word for word. By `mover-maps` (commit c29f1f4, after the base, not read by a second reader) the pattern without maps already decides how its maps act. The question may have to be put differently. `mover-maps` is in neither draft nor page.
4. **Grades of 2a and RECOVER** are "as filed"; they are not among the statements in `N:stages`.
5. **Page:** a theorem about κ⁺ of L[V] is stated there with κ⁺, which is weaker and shorter (`level_two_plus`). `inner_fails` has two hypotheses; no example without hypotheses is known in Lean.

## Oddities of the present ROADMAP, left as they are in the details

- The header says 14:13 CST; entries go to 23:14.
- Stage 3, "Lacks", still names δ that is not ample as missing; for ω·δ = δ this is done (`closed-delta`, `low-delta`). The cell also holds proved results.
- Stage 5 is called "I3 and I2"; nothing under "Has" is about I2.
- A full stop is missing before "**The bound:**".
- `tag_passes` is in the lane file of `audit-26`, not in a module; the draft grades it [lane].

## Check

- `check.py`: the words of the details, without the added headings and column names, are the words of the old file in order. The missing stretches are whole lines, and they are in the draft (decisions, rule, title) or are heads of tables. 587 sentences, none lost. Two copies with one changed word and one copy with a missing line were reported as wrong.
- Every theorem name in the draft is declared in a module, except `tag_passes`.
- Table cells: at most 65 words.
- Page: +241 words with names and table bars, about +200 without them. The 121 names in brackets were checked in Lean (`scratch/Names.lean`, `Names2.lean`): each exists, no `sorry`, standard axioms only. The names added to `STATE.md` were compared with the declarations of the modules by a script.
