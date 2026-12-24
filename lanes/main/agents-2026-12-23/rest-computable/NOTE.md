# rest-computable: Gemini's decision of `RestK`, and what a computable version would give

24 December 2026, Claude (Opus 5.6), subagent. A scoped trial on part of row 14. **No safeguard stopped it.** As ordered, it ends after point 2, because of the answer to point 4. No module `RoadCrossRootRestComp*` was written.

## Missing

- **`RestDecided` is still not proved.** What is missing is exactly `Computable` for the function that `decRestK` gives (`missing` in `scratch/Code.lean`).
- `decRestK` could not be run here: in the interpreter it overflowed the stack before it gave an answer; the inputs were the empty tape and a tape with two rows (`scratch/Run.log`; stack size not raised, not tried as a compiled program). It is a decision in principle.
- I read the statements and definitions, not the 2,000 lines of proof; those are checked by Lean only.

## What `RestDecided` would give for the main targets (point 4)

**Nothing for `NamesC`, `NamesA` or `MainQuestion`, as far as the library shows.** They ask for a name on the tapes of a class and nothing for other tapes, so no test for the class is needed (`names_on_class`); on `OrdR`, the class with `RestK` added, the program `nameR` already answers at every rank below H without deciding `RestK` (`nameR_some`; `names_without`), and no module uses `RestDecided` or `RestTest` as a hypothesis. It would give one thing: a computable test for membership in `OrdR` on valid tapes with a rank.

## 1. `GeminiCrossRootRestDecide3.decRestK`

- **Predicate:** `RestK` of `RoadCrossRootLeafJoin`, the same as in `RestDecided`: P falls under rule 4, `Covered13 P`, and one of `ChainIn`, `SelfClosing`, `ReadIn`.
- **Hypotheses:** none. It covers all tapes, also those that are not valid or have no rank, so more than `RestDecided` asks. `decOrdR_uncond` needs valid and ranked.
- **Classical choice:** not in the program. `decRestK`, `decClosingG`, `decExprG`, `decIndexG`, `decExistsMK`, `mBound`, `kBound` are not marked noncomputable and have compiled code. The axiom `Classical.choice` appears through proofs. So it is a Lean program that is right by its type. **But the statement `DecidablePred RestK` alone says nothing about a program**: classically every predicate has one (`have_all_trivial`). The content is in the definition, not in the type.
- **Searches:** by `Nat.find`, each with a proof that it ends.
- **Empty cases:** none that matters. `RestK` has a member with 18 rows (`innT_rest`, older), and outside rule 4 the answer is no by definition (`rest_known`).
- No `sorry`, no `native_decide`; axioms: the usual three.

Gemini's memo says "RESOLVED" for row 14. For the row as worded ("deciding `RestK`") that is right in the sense above; for our statement `RestDecided` it is not.

## 2. The abandoned follow-up

- Claim `2026-12-24-0233-gemini-cross-root-rest-decided-comp`, target `RestDecided` itself. **The author gives no reason for stopping.** The file was last changed at 03:11, 38 minutes after the claim. The claim was closed at 05:46 by our filing, as stale, after the user said that no Gemini web agent was active.
- The draft is kept: `_Inbox/gemini/logic-unity/processed/not-filed-2026-12-24/GeminiCrossRootRestComp.lean`, 3,193 lines, no `sorry`. It goes to the end: codings, a Boolean test with a proof of `Computable` for each clause, `restKB`, `restK_computable`, `restDecided`, `ordR_test`.
- It does not build. The filing counted 7 errors. The recorded ones that I looked at (lines 419 to 3173) come from the name `JointInput`, which is not found; the last theorem `clsR_iff` fails after it.
- **So the missing step looks technical, not mathematical:** the mathematics (elimination of t, bounds for m and k) is in the checked module `RestDecide3`, and the draft repeats it. This is a judgement from the log. Errors can hide behind the first ones, and I did not repair or rebuild the draft.

If `RestDecided` is wanted for its own sake, to close the row, the draft is the place to start: first make `JointInput` known to it, then build.

## 3. Texts

Both rest on a result by Gemini whose statement was read here; its proof is checked by Lean.

**cross-root/EXPOSITION.md.** Old: "No program is known that decides it."

New: "A Lean program that decides it, for all tapes, is by Gemini [`GeminiCrossRootRestDecide3.decRestK`; statement read by N:rest-computable]; it could not be run in a test, and that it is computable in the sense of mathlib is not proved."

**PROVISIONAL-GEMINI.md.** Old: "a `DecidablePred`; the target asks for `Computable`, so at most a part"

New: "a `DecidablePred` without hypotheses, with compiled code, so a decision in principle; statement read by N:rest-computable. `RestDecided` asks for `Computable`: not proved; a draft that does not build is kept. It gives nothing for the names targets"

**ROADMAP-DETAILS.md.** Old: "(`RestK`: compared, not decided)"

New: "(`RestK`: compared; decided by a Lean program of Gemini, `decRestK`, statement read by N:rest-computable; `Computable` not proved)"
