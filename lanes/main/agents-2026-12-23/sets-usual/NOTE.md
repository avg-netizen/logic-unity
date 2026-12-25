# sets-usual: ACA₀ with induction for all formulas does not derive the consistency of the usual coded second-order arithmetic

24 December 2026, Claude Opus 5.6 (subagent). Namespaces `LogicUnity.CrossRepo.WeakBase.Gts.Hil` and `.Gts.Unp`.

## What is missing

1. No theorem says that the axioms coded in `Gts.Hil` are those of `SOx`, the list of sentences of Lean. That the sentence `u2Sent` speaks about the same system is seen by reading `RoadWeakBaseGtsHilDrv` and `RoadWeakBaseUnprovCond`; what is proved about both: RCA₀ derives that the coded system S is consistent if and only if the usual one is, and what `SOx` derives, S derives on codes (`dv_of_prv`, lane godel-sets).
2. Nothing on systems above `SOx`, nor on comprehension with ∀X.
3. No second reader for the five modules.
4. The head comment of `RoadWeakBaseUnpSetMain` still says that the converse of `sSent ⟹ u2Sent` is not proved. The module is of another lane and was not changed.

## What is proved

* **`Gts.Hil.der_hv`**: in every model of RCA₀, if d is a derivation of S, the usual system (set variables, comprehension as axioms, no set terms) derives the end sequent of d, written as ¬A₁ → (¬A₂ → … → ⊥). `s_u2_iff`: S has a derivation of the empty sequent iff the usual system derives ⊥.
* **`Gts.Unp.u2_s_iff_prv`**: RCA₀ derives `u2Sent ⟺ sSent`.
* **`Gts.Unp.sox_u2`**: `SOx` (ACA₀ with induction for all formulas) derives neither `u2Sent` nor `u2Pi1`. `u2_between`: ACA₀ does not derive `u2Sent`, Π¹₁-CA₀ does.

Gödel's second theorem for this system is known; new here is only that it is checked in Lean for the sentence `u2Sent`.

## How

* `RoadWeakBaseUnpSetUCal`: working in the usual system with a list of assumptions; from `RoadWeakBaseUnprovPaCal` by a script. New: ∀X, comprehension with a new set variable (`cmp_el`), and A(t) → ∀x(x = t → A(x)) for A without ∀X (`leib`), by comprehension and the axiom s = t → (s ∈ Y → t ∈ Y).
* `RoadWeakBaseUnpSetURev`: the translation. t ∈ {x : A} becomes ∀x(x = t → A(x)). So no term is put into A, and set terms inside set terms make no difficulty.
* `RoadWeakBaseUnpSetURpl`: if ∀x(x ∈ Y ↔ A(x)), then F({x : A}) ↔ F(Y) (`rpl_all`). Σ⁰₁ induction on F, with all open places filled by free variables.
* `RoadWeakBaseUnpSetUMain`: Σ⁰₁ induction on d, twelve cases. `RoadWeakBaseUnpSetUCon`: the sentences.

About 1450 lines with comments; more than the estimate of 880, about a third of them made from `Unprov*` by scripts.

Axioms of `u2_s_iff_prv`, `sox_u2`, `u2_between`: propext, Classical.choice, Quot.sound. Official build and kernel replay of the five modules: exit 0 (`scratch/build1.log`, `scratch/replay.log`). Commit 4d83aa9.

## Texts

`texts.py` (item 1, five places, check: bad 0): the row and two sentences at the table "Which system derives what", one passage in "With variables for sets" of `lanes/main/weak-base/EXPOSITION.md`, row 9 of `ROADMAP.md`; `LOGTEXT` is the paragraph for `cross-root/LOG.md`. Not applied.
