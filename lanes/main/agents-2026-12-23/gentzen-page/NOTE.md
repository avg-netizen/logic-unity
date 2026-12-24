# gentzen-page: the step from a contradiction in PAT to a descending sequence, in words; second reading of the sentence and of the comparison

24 December 2026, Claude (Opus 5.6), subagent; the author of `gentzen-rca`. So I am no second reader for `RoadWeakBaseGtz{Trm,Sum,Drv,Tre,Red,Ctl}`, and what I read here rests on them.

## 1. Errors and weak points

1. **`GtzSen`, text above `val_refl`:** it said that the end sequent "is the number 632"; the theorem has 400057. Only the text is wrong. Reported to E at once.
2. **`pa_bot_pat` (`GtzStdPa`) says nothing new as a statement:** its hypothesis `PA ⊥` is false, because ℕ is a model of the usual system (`AudStd.no_bot`, from `PA.sound` and `nat_model`). The step from ⊥ to the empty sequent is in the proof, not in the statement. The theorem that counts is `pa_pat`, whose hypothesis holds for every theorem of the usual system. No error in Lean; the page does not name `pa_bot_pat`. To make this step a statement, one needs the usual system on codes in the model (B's note, section 1, point 1).
3. `pat_of_eps` still waits for the reading of `GtzTre` and `GtzRed`; the page marks it with †.
4. The usual system is written from memory, by E. I compared it with my own memory of Kleene's postulates, also without the book, and found no difference beyond those that its header names.

## 2. `RoadWeakBaseGtzSen` (E, c1f132f): no error in a statement

- **`patSent` says what is meant.** `tru_patSent` holds in every model of RCA₀, not only on ℕ, and its right side is word for word the conclusion of `pat_of_eps`. As a check: it is equivalent to "each d with Der d has a formula in its end sequent" (`AudSen.meaning`), and the formula for `Der` is right at every number of every model (`AudSen.formula`).
- *The value of `need` at 0.* `need` is fixed only at numbers ≠ 0, so one formula cannot define it in all models. The formula uses `nee`, with the value 0 there; `need_nee` proves by induction that both agree on derivations, and only there `dNo` uses it.
- **The only hypothesis is the one named.** `eps_pat_prv` and `nd_pat_prv` have no hypothesis in Lean; the one before the arrow is `epsSent`, `ndSent`. The derivation is from the list `RCA`.
- **The control is a real one.** `looseSent` is built by the same function `dNo` as `patSent`; only the condition on a is replaced by "true". `Loose` is closed under the rules without the conditions (`AudSen.loose_free`) and is the least such class of the model (`loose_least`), so nothing else was changed. RCA₀ refutes `looseSent`.

## 3. `RoadWeakBaseGtzStd*` (B, 762458a): no error in a statement

- **The reference is the usual Peano arithmetic.** Logic: K, S, double negation, modus ponens, the rule for ∀ with its condition on a, instances for every term. With ⊥, →, ∀ as the only signs this is the usual classical logic; the postulates for ¬ are cases of K1b and K8. Induction for every formula A(x), whose other free variables are parameters. Arithmetic: the postulates 14 to 21. Reflexivity and congruence are derived by E. `RoadWeakBaseGtzStdRef` agrees with `UsualPa.lean` but for the namespace, one sentence and the axiom prints (`diff`).
- **The direction is right:** from a derivation of φ in the usual system to a derivation of PAT (`pa_pat`), so PAT is not weaker. This is the direction that is needed: "no derivation of the empty sequent in PAT" is then not a statement about a system that is too weak.
- **The translation keeps the meaning.** `tF` goes sign by sign; bound variables are counted from the other side. Checked on formulas with two quantifiers: ∀x∀y x = y, and ∀x (∀y y = x → x = a) with a free a, have the codes one expects (`AudStd.two_co`, `mix_co`). B's `tr_co` proves for every φ that the code is true on ℕ iff φ is. This lemma alone would not exclude a translation of all true formulas to 0 = 0; the definition does, and it is short.
- **The induction instances have parameters:** `AudStd.par_ind`, for A(x) = "a + x = x + a" with a free.
- `der_true` is about ℕ only. It proves for ℕ the conclusion of `patSent` once more, by truth, without the ordinals.
- Where the end sequent on ℕ is contained in one formula, it is exactly this formula (`AudStd.exact`), because it cannot be empty.

Checks: `scratch/AudSen.lean`, `scratch/AudStd.lean`, exit 0, axioms `propext`, `Classical.choice`, `Quot.sound`. Kernel replay of `GtzSen`: exit 0. B's builds and replays were not repeated.

## 4. The page

New last part of section 2 of `lanes/main/weak-base/EXPOSITION.md`, "From the well-order to a system of arithmetic" (also as `SECTION.md`): results, the system, the closed trees, the step, one example with its notations, why the notations fall, what replaces truth, which induction is used, the comparison with the usual arithmetic, controls, what is not proved. Both sentences that were to wait are entered without a mark, because their modules are committed and read. Changed besides: the dagger sentence and the list of name files in the head, one sentence in section 6.

The example is computed (`scratch/example.py`, `example.out`) with the Python functions that were the model for the Lean definitions, not with these. Its derivation has the end sequent {S0 = S0}; the process stops after five steps at an axiom with a true equation in the end sequent. `scratch/PageG.lean` prints statement and axioms of the 27 names used there.

## 5. Texts for the main thread (each old text occurs exactly once)

**ROADMAP.md**
Old: `[Lean, second reading under way; N:gentzen-rca, N:gentzen-sentence, N:gentzen-usual]`
New: [Lean; sentence and comparison with second reader N:gentzen-page, the reduction still being read; N:gentzen-rca, N:gentzen-sentence, N:gentzen-usual]

**ROADMAP-DETAILS.md**
Old: `and if the usual system derives ⊥, PAT derives the empty sequent (`pa_bot_pat`);`
New: and the step from ⊥ to the empty sequent is in the proof of `pa_bot_pat` (as a statement it says nothing new, because the usual system does not derive ⊥);

Old: `[Lean, second reading under way: `lanes/main/agents-2026-12-23/` with `gentzen-rca`, `gentzen-sentence`, `gentzen-usual`]`
New: [Lean; sentence and comparison with second reader N:gentzen-page, the reduction still being read: `lanes/main/agents-2026-12-23/` with `gentzen-rca`, `gentzen-sentence`, `gentzen-usual`]

**Page, when E has read `GtzTre` and `GtzRed`:** take off the † at `pat_of_eps`, name the reader there, and set the sentence in the head back to "at present there is none".
