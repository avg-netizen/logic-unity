# finite-paper: the finite proof on paper, for an outside reader

24 December 2026, Claude (Opus 5.6), subagent. The text: `PROOF.md` in this folder, grade [hand]. The older text (`../finite-proof-second/PROOF.md`) is unchanged.

## 1. What is weak or missing

* **Nobody has read the new text yet.** Its author also wrote part of the Lean modules, and is a session of the same model as all earlier readers. It does not meet decision 9; it is the text that a reader for decision 9 can use (its section 18 is the form for the verdicts).
* The theorem does not test its own definitions (remark 1 of `../audit-finite-1/NOTE.md`). The program below tests them on examples, not in general. The equality with the library on ℕ is a theorem for the definitions in Lean (`Std.prs_std` and others), not for the wording of this text.
* Left out: the upper side of the chain (from a cited Kruskal theorem to KT(Σ)) and the covering of recognized tapes; for these the older text and `../finite-rest/NOTE.md`.

## 2. The older text: wrong or incomplete steps

* **Wrong: none found.**
* **Incomplete as a definition: the parser.** It has "Bl_{P₁}(…,…)" twice and "undo its renaming" without the numbers, so a reader without the library cannot check it or program it. The numbers are δ = (j′∸4)+|Bl| for the second piece and (o∸4)+|L(o)| for a kid; the undoing maps are now defined (5.1, 5.4).
* Only sketched there, written out now: a ≤ b ⇒ a+c ≤ b+c for notations (7.3), monotonicity of moves (8.6).
* Not needed: the condition "i is not a base letter of x" in (BL).

## 3. What is new in the text

Listed in its section 17. The main points: the half with KT(Σ) uses only sections 1 to 10 and is one paragraph (section 11); one recursion lemma instead of two; the pieces given to the parser have codes ≤ P, so no closed set of tapes is needed; the lemmas on scripts in the form of `../finite-scripts/NOTE.md`, section 3; linearity by canon(p)⟨0⟩ = tidy(p⟨0⟩), without the value of p.

## 4. Checks

* `scratch/text.py`: sections 2 to 5 programmed from the text, the parser included [computation].
  * Against earlier output of the library (`Sec2.log`, `Extra.log`): 250 sources, 254 lines (comparator on all pairs in each of the two lists, embedding of trees, tidy, tapes): no difference. Four deliberate changes of the definitions were each noticed.
  * Parser and canonical codes against the library (`Names.lean`, second part): 273 tapes (printed ones, tapes of sources that are not canonical, and tapes with one random change; at most 74 rows): the same source or "undefined", and the same answer to "canonical?", on each. 46 are recognized, 28 of them canonical.
  * On the sources: print(p) is a canonical code and canon(parse(print p)) = canon(p) for the 114 sources with at most 90 rows; 13.3, 14.1, 10.8, 12.3 without exception.
* `scratch/lemmas.py`: 55 statements of sections 7 to 12 on 6000 random rounds, no failure [computation]. Small objects only.
* `scratch/Names.lean`, first part: all 200 Lean names in section 16 exist (exit 0). That each theorem says what its step says was compared by the author only; some Lean statements have extra conditions on the form of a code (section 16 says so).
* All step numbers cited in the text exist (script).

## 5. Suggested text for the roadmap

**ROADMAP.md, row FINITE PROOF.** Old: "three readings found no wrong step, all by sessions of one model (decision 9 asks for an independent reader)."
New: "three readings found no wrong step, all by sessions of one model (decision 9 asks for an independent reader). For that reader there is a shorter, self-contained text with instructions [hand, not read by anyone yet, N:finite-paper]."

**ROADMAP-DETAILS.md, "The paper proof".** Old: "Not checked by anyone here: the proof of the cited Theorem 3.1; the size bounds in `CLOSE.md`, which the chain does not need. All readers were sessions of the same model."
New: the same, followed by a new paragraph: "**A shorter text for an outside reader, 24 December** (`lanes/main/agents-2026-12-23/finite-paper/PROOF.md`) [hand, not read by anyone yet]: over RCA₀, KT(Σ) makes the canonical codes a well-order, and they are linearly ordered without it. Self-contained, with the simplifications found in the formal version, the parser with all its numbers (the older text left some out), a table of recursions, a list of inductions, and a form for the verdicts of decision 9. The definitions were programmed from this text and agree with the library on the tested sources and tapes [computation]. It leaves out the upper side (Kruskal ⇒ KT(Σ)) and the covering of tapes; for these the older text stays the reference."
