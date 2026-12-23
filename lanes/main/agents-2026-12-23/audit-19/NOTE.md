# Audit 19: Track A, measures on the sets of a structure, and the plain statements

Claude (Opus 5.6), 23 December 2026. Commits read: b56b73a, 893c5f9, bf13f44, 8c2c7a3. **CROSS-ROOT stays open.**
Method: definitions and main statements were compared with notes, docstrings, log and exposition; proofs were read only where a point depended on them. No theorem was found false or empty. Checks in `scratch/`: `VacTrack.lean`, `VacPart.lean`, `VacArith.lean`, no errors, no `sorry`, usual axioms. No module was changed.

## Wrong or misleading

1. **ROADMAP, row Track A: "One construction producing all four families with compatible maps: stated as `Common`".** `Common` is not that. It asks for one object with the laws and a map *from* each family *into* it. Nothing leads back: a map from the critical names to one of the other three exists iff `Limit.Exact` (`back_iff`). And it says nothing about the families together: `Common` holds iff it holds for each one alone (`common_single`). Remarks in the note and the log.
2. **"Patterns" are not patterns.** The names of `pins` are all words, with the critical point of the word as value; no deck and no tape occurs in the family. The note and the module say so, ROADMAP only "pins (patterns of embeddings)".
3. **`linear_not_wellFounded`** is true, but the example has no definable choice, and no structure on ℕ has (`no_choice_on_nat`): with `Choice` almost all points are limits (`limits_large`). So it shows only that the fields of `Measured` do not suffice. Remarks in the note and the log.
4. **`fresh_not_disjoint`** refutes "the support of P*Q is as large as both supports together" as a rule for all pairs, by the pair P, P. It says nothing about two different names, and any positive number would do for the size of the support (`no_sum`). Remarks in the note and the log.
5. **`SeqOne`** is weaker than its comment. The bound y < x stands inside "exactly one", so the text says: one entry *below x*. The statement of the comment is true (`seqOneStrict`, from `entry_iff`).

## What `four_common` tells a reader

- It tells: under total F each of the four families obeys the laws. By `laws_iff` this means that it embeds, in exactly one way, in the critical names over ℕ. Hence the four realize the same tapes (`four_tapes`).
- It does not tell: that the families are produced by one construction; that they are the same (three of them are, `three_same`); anything about patterns of resemblance, ptykes, other orders than ℕ, ultrafilters beyond their profile, or idempotents with the identity as profile.
- **Are the laws too strong?** They are what "isomorphic to a part of the critical names, closed under the arrows and with all marks" means, written without that object; `laws_iff` proves this and has a real proof (common omissions, `Laws.join`, `Laws.descend`). `common_iff` adds nothing. The laws are not neutral: they contain the action of the initial model on the marks (`point`, `slot`). Every lawful family lies between the marks and the critical names (`marks_in`).
- Where the laws have content: for pins, tables and idempotents the omission *is* the arrow of uᵢ and the support *is* the set in the law, by definition; only the fresh product is a theorem. For the critical names it is the other way round: the fresh product is defined as the minimum, and the support is a theorem. Supports and fresh products are determined by the other data (`supp_forced`).

## Are the families what their names promise?

| Family | Object | Remark |
|---|---|---|
| `pins` | all words, equal if the critical points are equal | see 2 |
| `tables` | the idempotents other than the identity in the inverse limit | not the tables themselves |
| `idempotents` | free idempotent ultrafilters on nonempty lists with a profile other than the identity, equal if the profiles are equal | as said |
| `critical` | names of the critical predilator over ℕ | as said |

The other refuted readings are refuted as the note says: `literal_fails` for every choice of marks; `slots_fail` for every renumbering, with the omissions still uᵢ; `whole_fails` if a point lies below the first critical point; `fragment_not_closed` for one exception and d below the first critical point only. The images 8, 6, 5 in the comment to `third_support` are right [computation]; Lean proves that they differ.

## `Measured` and the published notion

The source is the note's report of Gitman and Welch; the paper was not read here.

- Amenability for families given by one relation, and `press` with one function h for all parameters: these fit weak amenability and normality in M, since M contains the family and can choose the constant. With amenability and `Choice`, `press` follows from normality for each parameter; `Decided.press` is this proof.
- κ-completeness is part of the definition quoted and is no field. With `Choice` it follows for families given by one relation (`complete`). Remark in the note.
- `Common` is the published "countably complete": the intersection must be nonempty, not large. It is asked of all sets of the filter D, not only of sets of the structure. If D is generated by the latter, this is the same [hand]. It is sufficient, and not necessary.
- **`order` meets the hypotheses in a real way**: normality is Fodor's lemma, and amenability and projections need the argument with ω^k. But the measure is simple: a section is decided by the multiples of ω^k beyond some point. No large cardinal is involved, as the note says.
- **`shadow R a = shadow T b` does occur for different structures**: for any regular uncountable θ and θ', the set of limit ordinals below κ has a name in both iterates and is large in both (`common_occurs`). So `compare` is not vacuous.

## `PlainMore` and `PlainArith` against the exposition

Every definition and statement was read against sections 2, 4, 5 and appendices B, D, F, as they stand now. They agree, apart from point 5. The type of every number in the main statements with formulas was printed (`scratch/Types.log`): exponents and factors are ordinals, numbers of rows, moves and copies are natural numbers. The one exponent of type ℕ, 3 in ω^(ω^3) of `OutsideKnown`, gives the same ordinal. The two statement files, and the three proof files without `autoImplicit false`, compile with it switched off.

Less than the exposition, though not wrong: `LeastComputed` starts from a tape of `OrdK`, the exposition from a name; `CoveringKnown` does not contain the arbitrarily large sets of tapes without a covering.

## Docstrings to correct (`lean/LogicUnity/CrossRepo/`)

- `RoadCrossRootPlainArith.lean` 64-65: `SeqOne`, point 5. Either say "exactly one entry below x (for x > 0)", or state `(∃! y, Entry x n y) ∧ ∀ y, Entry x n y → 0 < x → y < x`.
- `RoadCrossRootPlainArith.lean` 6: "to sections 2 and 4 for the last two parts"; `TapesClosed` in part 2 belongs to section 4 too.
- `RoadCrossRootMainTrackTests.lean` 13 and 160-161: "for all pairs" is refuted, by P*P = P; point 4. Line 15: "one fixed fragment"; proved for one exception and d below the first critical point.
- `RoadCrossRootMainTrack.lean` 39 and 43: add that in three of the four families omission and support are defined by the words uᵢ.
- `RoadCrossRootMainCoitPartExamples.lean` 12 and 304: add that `linear` has no definable choice.

## For ROADMAP.md (not edited)

- Row Track A, Lacks: "One construction producing all four families. Proved is less (`Common`, `four_common`, total F): pins (words, by their critical points; no patterns), table idempotents, idempotents up to profile, and critical names over ℕ each satisfy the same laws, and so embed in the critical names in exactly one way." What is proved would better stand under "Has".
- Row Track A, Has: the maps between idempotents and tables need no measure; the measure is needed between idempotents and cuts of points (`cuts_are_idempotents`).
- Row TRACK A: "the statement exists" holds for "the same laws", not for "one construction".
- Row 3: "an example without a total measure `order_compare`" needs `no_total_measure` beside it, and holds at ω₁; `order_compare` is for all regular uncountable θ. The rest of the sentence agrees with Lean, also "false for 'at most θ' at θ = ℵ₁".
- The sentences on `RoadCrossRootMainTrackOrd` and on `Long.initial_part` were added during this audit and were not checked.

## Not checked

Proofs line by line; the literature; [computation] entries of the lanes; the lanes running at the same time and their modules; START-HERE.md; everything on the blocked list. Entry 20 (`Limit.Exact`) was recorded during this audit. The question itself was not worked on; `back_iff` only says what `four_common` leaves open.
