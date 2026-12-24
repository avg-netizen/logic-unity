# audit-rep: second reading of `named-rep` and of the ceiling theorems

Date 2026-12-24. Read: `RoadCrossRootMainBenchNrp{Def,Min,Add,Mul,Ext}.lean`, `BenchCfxCeil` (all), `BenchEnxCeil` (statements only), `../named-rep/NOTE.md`. No module is changed. Own theorems: `scratch/AudRep.lean`, `scratch/AudRes.lean` [Lean, scratch only]. S is a strictly increasing map of the indices.

**Answer.** No theorem of `named-rep` is wrong, and the five parts hold for β + ξ (every β) and ω·ξ. But the sentence of its note "this gives the second way of decision 7" says too much. The restriction theorem has a hypothesis that excludes the most natural property, and the closure is justified only for the condition on S, not for the stops. The first gap is closed in scratch (`gen_parts`). The second is a judgement for the user.

## 1. Wrong or too strong

1. **The hypothesis `inv` of `closed_parts` is too strong for "arbitrary finite observations".** It asks that Φ depends only on the type of the closed set around the points. The property "these points are the places s of a copy of P" does not meet it (`restr_not_inv`). Example, S = ω·ξ: P is the pattern of a closed set with ω^ω and ω^(ω+1), s the place of the second. ω^(ω+1) has the property. ω^ω does not: below it there is no y ≠ 0 with ω·y = y. An embedding takes ω^ω to ω^(ω+1) (`mul_moves`), so both have the same type.
   *Repair* (`gen_parts`, for every S with least copies, also m = 0). Weaker hypothesis: each tuple with Φ has it because of some pattern around it, that is, all copies of this pattern have Φ at these places. It follows from `inv` (`gen_of_inv`) and holds for all restrictions (`gen_of_restr`). Conclusion: one finite list for all worlds; the listed parts of all copies have Φ; each minimal tuple is such a part of a least copy; below each tuple with Φ there is such a part. Lost: a listed part need not be minimal in every world. Example [hand], ω·ξ: Φ(x) = "x = 2, or x = 1 and ω³ is in the world". In the world 3 the point 2 is minimal, in the world ω³ + 1 it is not.
2. **"What order and movers alone can give" (ROADMAP.md) is the wrong heading for `ceiling`.** `Inv EmbB` means "kept and reflected by the embeddings of `mrb`". `Fst` is defined from order and movers alone and is not such a property (`fst_not_inv`); nor is `Nlim` for the embeddings of `enx` (`nlim_not_inv`). Also "relations with quantifiers over all points are not covered" draws the line in the wrong place: `Easier` and `Tight` have such quantifiers and are covered. The line is: kept by these embeddings or not. The theorem itself is right.
3. **"`Types` fails because of 0" is incomplete.** 0, 2 starts with 0 and is no copy either, because the stop 1 is missing (`rep_types_zero`).
4. **A closed set does not have one pattern.** The list G may repeat pairs, so (D, G) and (D, G ++ G) have the same copies (`many_patterns`). `rep_iso` is right as stated ("copies of one pattern"); "the pattern of a set" needs a choice.
5. **"Fixed before the proofs"** is true for the theorems of `named-rep`: `3342617` at 00:47, first compiled file 00:49, `c7a0172` at 01:02, section 1 without removed lines since. But `ClS` and finite closed hulls for it were already in `named-mover` (`ea45203`, 23:45). So the closure was chosen when part of the result for it was known.

## 2. Decision 7, sentence by sentence

| requirement | finding |
|---|---|
| independently specified calculus | yes. `GoodN` is a decidable check of the data. Patterns without copies exist; occurrence is a separate decidable test |
| closure defined from the intended structure | in part. `ClS` mentions no patterns. Condition 3 comes from S. The stops come from **all** movers of the order, not from those that respect S. So `ClS` is two closures side by side, one for the order and one for S |
| all finite closed diagrams represented, with the intended copies | yes (`rep_closed`, `rep_iso`), for every strictly increasing S; uniqueness of the pattern no (1.4) |
| what restriction to arbitrary finite observations preserves | by `closed_parts` only for properties of the type; with `gen_parts` also for parts of patterns |
| closure and embeddings justified by themselves | condition 3: yes, the reason in section 1 carries (preimages stay in the world, one decomposition, decidable inside the set; the agreement with Carlson's definition rests on the quotation in the lane `closed-sets`, which I did not check). 0: yes. Embeddings: yes. **Stops: no**, the note says itself that nothing there answers the objection |
| fixed beforehand | yes for these proofs, with 1.5 |
| lying in a larger copy is not enough | respected: `rep_closed` is about the sets themselves |

*For the author on the stops* [hand]: movers that respect ω·ξ fix every point below ω^ω (`mul_emb_fix`). With them the first point that x cannot reach would be x + 1 there, and finite sets would have no finite hulls. So the obvious repair is not available for ω·ξ; the mixture is a choice, not an oversight.

**The type sees less than the embeddings, for β + ξ** (`types_miss`). S = ω² + ξ, world ω³ + 1: 0, 1, ω³ and 0, ω, ω³ are closed and have one pattern. But every embedding of this world fixes ω² = S 0, so the exponents 0, 1, 2, so 1 and ω. So "x = 1" is kept by all embeddings of this world, and the pattern of 0, x, ω³ does not show it. This does not contradict `rep_recover`. For ω·ξ the type and the embeddings see the same [hand].

## 3. Definitions

- *World.* "x j is a value of S" quantifies over all ordinals. It makes no difference: x ≤ S x, so the preimage is a point of the world (`value_inside`). S x outside the world: nothing is asked, which is right for condition 3.
- *Empty set.* It is a copy (of the pattern without points) but not closed in a world > 0; `rep_closed` and `rep_iso` treat it apart. In world 0 it is closed. World 1: {0}, right.
- `IsoS` does not mention "value"; for closed sets this follows from the graph. `HasType` uses the least hull; right.

## 4. Statements and proofs

`add_passes`, `mul_passes`, `minC_add`, `exists_hullE`, `rep_parts`, `mul_rigid`: statements say what the note says; I read the proofs and found no gap. The programs depend on β, and the one for occurrence also on the world.

## 5. What is left as content

**Test with a bad S.** `spike` itself does not transfer, because ω³ + 1 is a value there. With spk x = ω^x + 2, except ω^x at x = ω² + ω and x = ω³ + 1, a pattern of five points has the copies with exponents (1, 2) and (0, 3) and no least copy (`spk_not_least`). For this S everything in `closed_rep` holds except the first clause: closed sets = copies, isomorphism, recovery, finite hulls, also `Lies` and `Few` (`spk_rep`). So the author is right and could say more: **four of the five clauses, with `Lies` and `Few`, say nothing about S.** Content about S: least copies, the programs, and restriction, which uses least copies. Whether `closed_parts` fails for spk I did not decide.

**`Own` and `News` against the level without S (`still`).**

| S | new names (`News`) | conditions of its own (`Own`) |
|---|---|---|
| ω·ξ | in every world α > ω^ω (`mul_news`) | same worlds |
| β + ξ, β ≥ ω^ω | in every world α > β (`add_news`) | same worlds |
| β + ξ, 0 < β < ω^ω | in no world (`add_no_news`) | along ω^ω (`add_own`); not in every world [hand] |
| β = 0 | no: the identity | no [hand] |

So the level is informative by these two conditions for ω·ξ and for β ≥ ω^ω. How much: for ω·ξ a pattern of `mrp` and the number of finite exponents; for β + ξ the exponents of β as constants [hand, author; I agree]. Below ω^ω the patterns for ω·ξ have at most one copy each.

## 6. The ceiling theorems

`ceiling`, `ceiling_level`, `ceilingN`, `ceilingN_level`, `enx_names` say what the roadmap says after the change of the heading. `ceilingN` needs a world > 0. "That number as its ceiling" is right for the embeddings of `enx` only; `nlim_not_inv` shows that it is not a last bound.

## 7. Verdict on the completion test, for `rep S` with S = β + ξ or ω·ξ

- **Met:** 1, recursive finite calculus with the four results (hypotheses stated). 2, which embeddings the patterns recover. From 6: represented closed sets with the intended copies; `Few`.
- **Not met as it stands, repaired in scratch:** from 6, restriction to arbitrary finite observations (`gen_parts` is not in the library).
- **For the user to judge:** from 6, whether stops of all movers are an acceptable closure for a structure with S, without a reason of their own; whether "fixed beforehand" is met although hulls for this closure were known; whether so little information from S is enough for a level with a moving map.
- **Not met:** 3, comparison under iteration: nothing proved for `rep S`; its definitions use only the indices, so I expect the same answer as for `nmv` (nothing about the measures) [conj]. 4, strength bounds. 5, use in a proof. `Types` fails, so the first way of 6 is closed.

`rep S` is not a finished level. I would not call requirement 6 met before `gen_parts` is in the library and the user has accepted the stops.

## 8. Not checked

The proofs in `BenchEnxCeil` and the other `Cfx`, `Enx` modules; the proofs of `mrp` below this level (read in `audit-movers`); Carlson's text; the programs were not run; hand claims are marked. My own scratch theorems have no second reader.

## 9. Checks

Kernel replay of the seven modules: exit 0 (`scratch/kernel.log`). Axioms: Nrp 156 declarations, CfxCeil 26, EnxCeil 34, only propext, Classical.choice, Quot.sound (`scratch/AxRep.log`). Scratch files compile against the official build; eight main theorems printed with the same three axioms (`scratch/AudRes.log`). No `sorry`, no `native_decide`. No safeguard stop.

## 10. Corrections

Each old text occurs exactly once in its file (`scratch/corr.py`).

1. **ROADMAP.md**
   Old: yes, `add_passes`, `mul_passes` [Lean, statements read by the main thread, not audited] | representation theorem `closed_rep`, restriction `closed_parts` [Lean, not audited]; closure (0, stops, preimages of S) fixed before the proofs.
   New: yes, `add_passes`, `mul_passes` [Lean, second reader N:audit-rep] | representation theorem `closed_rep` [Lean, second reader N:audit-rep]. Restriction `closed_parts` only for properties that depend on the type of the closed set around the points; this excludes "part of a copy of P" (`restr_not_inv`), which a weaker hypothesis includes (`gen_parts`, Lean in the second reader's scratch). Closure (0, stops, preimages of S) written down before these proofs, but the stops are computed with all movers, not with those that respect S, and have no reason of their own; whether this meets decision 7 is for the user to judge.
2. **ROADMAP.md**
   Old: **What order and movers alone can give:** every fact about finitely many points that the embeddings keep and reflect,
   New: **What the embeddings of `mrb` can show at most:** every fact about finitely many points that these embeddings keep and reflect,
3. **ROADMAP.md**
   Old: (`ceiling`) [Lean, not audited, N:closure-fixed]. Named movers and relations with quantifiers over all points are not covered. One such relation,
   New: (`ceiling`) [Lean, second reader N:audit-rep; N:closure-fixed]. This is no bound for everything defined from order and movers: named movers are not covered, nor are relations that these embeddings do not keep, and some of those are defined from order and movers alone. One such relation,
4. **ROADMAP-DETAILS.md**
   Old: **Closed sets for one named map (`rep S`)** [Lean, not audited; `lanes/main/agents-2026-12-23/named-rep/NOTE.md`].
   New: **Closed sets for one named map (`rep S`)** [Lean, second reader: `lanes/main/agents-2026-12-23/audit-rep/NOTE.md`, whose own additions are Lean in scratch only; `lanes/main/agents-2026-12-23/named-rep/NOTE.md`].
5. **ROADMAP-DETAILS.md**
   Old: These clauses are nearly automatic, since a pattern lists the whole type.
   New: These clauses are nearly automatic, since a pattern lists the whole type: they hold also for a map S for which some pattern has no least copy (`spk_rep`, second reader). A closed set has many patterns, since the list of pairs may repeat (`many_patterns`).
6. **ROADMAP-DETAILS.md**
   Old: whose least copies give exactly the minimal tuples (`closed_parts`).
   New: whose least copies give exactly the minimal tuples (`closed_parts`). The hypothesis excludes the property "these points are the places s of a copy of P": for ω·ξ, ω^(ω+1) lies above a fixed point ω^ω of S in a copy, ω^ω does not, and both have the same type (`restr_not_inv`). With the weaker hypothesis that each tuple with the property has it because of some pattern around it, there is still one finite list, each minimal tuple is such a part of a least copy, and below each tuple with the property there is one; but a part in the list need not be minimal in every world [hand] (`gen_parts`). For ω² + ξ the type sees less than the embeddings: 0, 1, ω³ and 0, ω, ω³ have one pattern, but every embedding of the world ω³ + 1 fixes 1 and ω (`types_miss`). Against the level without S: ω·ξ gives new names in every world above ω^ω (`mul_news`), β + ξ with β ≥ ω^ω in every world above β (`add_news`); for 0 < β < ω^ω there are no new names, but conditions on the copies along ω^ω (`add_no_news`, `add_own`).
7. **ROADMAP-DETAILS.md**
   Old: stops are one closure among several; `Types` and `Omit` fail because of 0; other maps of the exponents are open;
   New: stops are one closure among several, and here they are computed with all movers, not with those that respect S; `Types` fails because of 0 and because of the stops (0, 2 is no copy, `rep_types_zero`), `Omit` because of 0; other maps of the exponents are open;
