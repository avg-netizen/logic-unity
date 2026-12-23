# Audit 20: Track A over all linear orders; iterates of iterates and levels

23 December 2026, Claude (Opus 5.6). Commits b5a2e49 (`track-a-2`) and 8f1b912 (`partial-measure-2`), and the sentences on them in ROADMAP.md. No module and not ROADMAP.md was changed. No theorem is false or empty. Checks: `scratch/VacOrd.lean`, `VacSum.lean`, `VacLong.lean`, each EXIT 0, at most `propext`, `Classical.choice`, `Quot.sound`.

## Wrong or misleading

1. **`partial-measure-2`, section 1: full definability for a ZFC⁻ model with a weakly amenable measure.** The note expects it; it is not enough. `Long.define` covers formulas that quantify over all large sets of A (`predicate_union`). One needs separation and definable choice for formulas with the measure as a predicate. The mouse of 0# fails [hand]: 0# is definable over it with the predicate and is not in it. So the gap to the usual comparison is larger than the note says: it is there for mice whose universe is a model of ZFC⁻ too.
2. **`partial-measure-2`, section 2, table.** It says that decided sections, amenability and pressing down need `Rich M I`. They need nothing (`decide_free`, `amen_free`, `press_free`). Only the proper filter needs it.
3. **`partial-measure-2`, section 3, and the LOG.** For `iterable_iterate` the hypothesis "I is well-ordered" is missing. It is in the theorem and it is necessary (`index_wellFounded`).
4. **`track-a-2`, section 1: "nothing is added".** True over ℕ only; see `hasForm_iff` below.
5. **`track-a-2`: "with `Whole` there is one family only".** True for families with all laws, up to natural isomorphism. Without the law "each name is a relabelled mark" it is false (`top_whole`).

## Track A over all orders

* **`OrdFamily`, `OrdLaws`.** They say what the note says. Names are linearly ordered up to `same`; orders are in `Type`; arrows are given over ℕ only.
* **`Whole`** is the support condition of a predilator as published (Girard, in Freund's form): a name over Y whose support lies in the range of p comes from X along p. It is the same statement as `supp_cond` in the library, up to `same`. A family with the laws and without `Whole` is not a predilator; "form over all orders" should not be read as "predilator".
* **`hasForm_iff`.** From right to left the step with content is that over ℕ no critical name is added. The form is a part of the critical names over X, selected by the names of the family over ℕ. The other direction is transport along a map. So it is more than a formality, but gives no new information about the pins, tables or idempotents over other orders.
* **`ordLaws_iff`** has the content of `laws_iff`: comparisons of relabelled marks are forced by the laws over ℕ, now over every order. Uniqueness is automatic once a map exists.
* **`four_whole_iff`** is `four_same_iff` and `back_iff` (audit 19) in other words: a `Whole` form has a name for every critical name, and all names of the three families are marks. It is not further evidence for or against `Exact`.
* **`OrdLaws.wf_iff`** is new against audit 19. Over larger orders every form contains relabelled copies of all critical names, so the forms of pins, tables and idempotents preserve well-orders only if the critical predilator is a dilator. It does not say whether that holds.
* **`reuse_follows_iff`** is new against audit 19: the law of reuse is redundant iff `Exact`.
* **`still`** has all laws of `Laws` except reuse, with no hypothesis (`still_laws`). If `Exact` holds it is the critical family itself, so it is a model without reuse only if `Exact` fails. That arrows preserve order is not among the laws, and `still` need not have it; the note says so.
* **The two [hand] entries are right** and are now [Lean] (`VacOrd.lean`). `top_rest`, `top_no_map`: the critical names with a copy of X on top have all laws but the last and no map into the critical names. `ordStill_laws`, `ordStill_reuse`: the changed arrows over all orders.

## Iterates of iterates, and levels

* **`Rich`.** Equivalent to the proper filter. It holds with definable choice, or if I is nonempty without last element, so always along ω and at the cardinals θ of the comparison. It is a parameter of `iterate`, so every statement about `iterate` has to carry it. It is not asked where it could be dropped.
* **`sumIso`** respects order, seeds, the first iterate, maps of J, and the relations, functions and formulas of M. The lane does not state that it respects the measures. It does (`sumIso_large`; `sumIso_large_iff` for the named sets). Not stated: maps of I, and relations with parameters.
* **How strong are `define` and `witness`?** The elements named without variables form an elementary part of A for all formulas of `Lset` (`hull`). Other elements of A need not be named.
* **A structure far from the example.** If Ω has a normal measure on all its subsets, take all functions and relations: then `define` and `witness` hold for every relation C on every order A that begins with Ω (`fullLong`), and for every rule φ there is a C on A that obeys it, if A is well-ordered (`every_rule`). With such measures on Ω and Λ the other hypotheses of `initial_part` hold too (`full_initial`). So the theorem applies to every rule, from measurable cardinals. These iterates use all functions, not those of a level J_α[U].
* **Without large cardinals** I know only structures whose rule is definable from the order, as `attach`. A rule that enumerates L would give a weakly amenable, iterable measure over L, hence 0# [hand].
* **`hier`, "level", "club filter".** `clubs θ` consists of the sets of ordinals that contain a closed unbounded subset of θ, with the usual meaning. `iter_level` is what it promises: for each q the set with the number q, moved to ordinals, is the set of `hier φ (clubs θ)` at the place of q. Two reservations. The club filter is not a measure on the hierarchy beyond the iterate. "Level" means an initial part of a hierarchy that adds one set at each step; it is not a level J_α[U].
* **`Long.initial_part`.** The bounds f, g count the functions of M and N on Ω and Λ, not the functions into A and B. This is right and stronger than it looks: A may be long. The iterates must be well-ordered; `Long.wellFounded` gives this from `Common` and a well-ordered A. For the rule "nothing" all sets are empty (`empty_rule`) and the theorem only compares two order types; its content depends on φ.
* **`order_initial`** has satisfiable hypotheses (κ a successor cardinal above both numbers). The iterates have order types κ + m and κ + m', with one large set. It shows consistency of the hypotheses and a proper initial part, no more, as the note says.

## Docstrings to correct (`lean/LogicUnity/CrossRepo/`)

* `RoadCrossRootMainTrackOrd.lean:607`, `RoadCrossRootMainTrackOrdForms.lean:9`: "only one such family": add "with the laws, up to natural isomorphism".
* `RoadCrossRootMainCoitTwoSum.lean:11`: "the property passes to the iterates": add "along well-orders". The theorem at line 399 has the hypothesis, its comment does not name it.
* `RoadCrossRootMainCoitTwoLong.lean:11`: "existential formulas have witnesses": every formula has; say also that the formulas may quantify over all large sets.
* `RoadCrossRootMainCoitTwoExamples.lean:136`: "longer than its parts" is not proved; the definition is `sumIso` for ω and ω.

## For ROADMAP.md (not edited)

* Row 3: the sentence on `Long.initial_part` is right. Missing: θ regular, uncountable, above the numbers of functions, and well-ordered iterates; for `iterate` and `sumIso` the hypothesis `Rich`. "Full definability in the structure" should say "with the measure as a predicate".
* Row "Track A": the new sentences are right. After `hasForm_iff` add "made of critical names, not from the family's own data"; after `four_whole_iff` add "(the same question as `four_same_iff`)". The older words "over a normal measure, transfers between ordered-list idempotents and tables" still ask too much for the maps themselves (audit 19).
* Row TRACK A: right; "under total F" is missing.

## Not checked

`Exact` itself (entry 20 of the blocked list) was not worked on. The proofs of `fubini`, `Laws.extend` and `los` were read for hypotheses and direction, not line by line. The arguments with 0# are by hand from known facts. Published definitions were compared from memory; nothing was looked up. No official build was run.
