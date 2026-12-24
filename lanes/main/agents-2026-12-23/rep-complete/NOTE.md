# rep-complete: is there a reason for the closure of `rep S` that does not mention patterns?

**Short answer.** Yes, one: a set is closed iff *zero*, *value of S* and *tight* mean the same inside the set as in the world. It holds for every strictly increasing S, and it was found after the closure was defined.
What closed sets tell about the embeddings depends on S: everything for ω·ξ, not everything for β + ξ (any β > 0) and ω²·ξ. The level is not called finished here; that is for the user.

Order of this note: section 1 weak and missing, 2 to 4 the answers, 5 checks, 6 suggested texts, 7 next target. Section 0 is the statement committed beforehand (`250731e`) and was not changed.

Status of this section: **written and committed before any proof in Lean** (2026-12-24). What became of each item stands in the later sections.

## 0. The statements, fixed beforehand

Points are the ordinals below α. S is strictly increasing.

**Closed = nothing changes its meaning.** Three properties of points are defined by one quantifier over all points of the world:
- *zero*: no point is below x;
- *value*: some point z has S z = y;
- *tight*: x < y, and x can go to **every** point z with x ≤ z < y while y stays (go: by a strictly increasing map of the world into the ordinals).

Let A be a set of points. Read the same three definitions with the quantifier restricted to A. Call A *absolute* if for points of A nothing changes. This mentions no pattern, no copy, no representation and no "first point that x cannot reach".

- (A) Claim: for A not empty, finite or not, **A is closed (`ClS S A`) iff A is absolute.** For `Cl` alone: iff *tight* is absolute.
- Reason: a finite set of points can stand for its own diagram only if the facts about its points can be read off inside the set. Honest reservation: the reason was found after `ClS` was defined.

**What embeddings can do.** Two tuples have one *type* if they agree on order, zero, `Easier`, `Tight` (and, with S, on S x = y and on "is a value"). They *meet* if two embeddings into one world take them to the same tuple. A tuple is *determined* if it meets every tuple of its type, in every world.

- (B) Claim, without S (embeddings: `Scales` with 0 to 0): a finite tuple from 0 is `Cl`-closed iff for all i ≤ j the piece from x_i to x_j, **seen from x_i** (subtract x_i on the left), is determined. So `Cl` is the largest class of determined tuples that is kept by such cuts, and has the least hulls among them.
- (C) Claim: without the cuts `Cl` is not the least: there is a second family with finite hulls, kept by intersections and embeddings, all members determined, that contains {0, 1, 2, 4}; there {0, 4} has a smaller hull.
- (D) Claim, with S: for S = ω·ξ every closed tuple is determined. For S = β + ξ, **every** β > 0, and for S = ω²·ξ this is false, in worlds as large as one likes.
- (E) For S = ω·ξ closed is not the only determined kind: {0, 1, ω, ω², ω²+ω} is determined and lacks ω + 1.

**Maps that respect S.** (F) Take the first point that x cannot reach with the maps that respect S.
- With *embeddings* of `rep S` for S = ω·ξ: a closed set that contains 0 and a point y contains every n < min(y, ω). So hulls are infinite.
- With *strictly increasing maps with σ(S x) = S(σ x)*, not embeddings: {0, 1, 2, ω} is closed in the world ω + 1. So the infinite hulls belong to the first reading only.

**Iteration** (G): `takes_iff`, `its_copy`, `its_same`, `its_maps` carry over to the richer patterns. Expected difference: the map given by S itself keeps the richer patterns only if S is the identity below α, since S y is always a value.

All of (A) to (G) are now proved in Lean, as stated. Nothing had to be weakened.

## 1. Weak and missing, first

1. **The reason came after the definition.** Decision 7 wants it "fixed beforehand". It was fixed before the proofs, not before `ClS`.
2. **The list of the three facts is a choice.** Other facts with one quantifier do change in closed sets (`other_facts`): {0, 1, ω} is closed for ω·ξ, there is a point between 1 and ω but none in the set, and S ω = ω² is a point but not in the set. Zero, tight and value are the facts that the patterns record. "S x is a point" can be set aside for a reason (it depends on the length of the world, the three do not); for "there is a point between x and y" I know no reason except that no finite set of two infinitely distant points could keep it.
3. **"x can go to z while y stays" uses all strictly increasing maps**, also in the reading inside A, and does not look at S. The objection of `audit-rep` (stops know nothing of S) is not removed by (A).
4. **For β + ξ, β > 0, closed sets do not tell what the embeddings can do** (`add_undet`), in all worlds above a bound. This is worse than `types_miss`, which had one S and one world. The same for ω²·ξ (`sq_undet`).
5. **For ω·ξ the closed sets are not the only determined ones** (`mul_other`): so "determined" does not single out `ClS` there. I have no largest-class theorem with S. (B) is for `Cl` alone.
6. In (B) the types mention `Easier` and `Tight`, and the class has to be kept by cuts, pieces seen from their first point. That is what a later stage sees, but it is a condition put in; without it (B) is false by (C).
7. Open [conj]: with strictly increasing maps that respect ω·ξ all hulls are finite. Proved is one example, in the world ω + 1.
8. Not touched: a use in a proof; strength in Lean; general `mv b h`.

## 2. Answer 1: the closure

Modules in `lean/LogicUnity/CrossRepo/`, all names in the namespace `LogicUnity.CrossRepo.MainBenchMrp`. All results of this section are [Lean], without large cardinals.

**`RoadCrossRootMainBenchRpcAbs`**
- `abs_iff`: for S strictly increasing and A not empty, finite or infinite: `ClS S A` iff `Absolute S A`. `cl_abs`: `Cl A` iff *tight* means the same in A.
- `abs_witness`: the same with witnesses. A contains for x ≠ 0 a point below x, for each value y a z with S z = y, and for x < y not tight a point z, x ≤ z < y, where x cannot go. *Which* z is not said; that it can be taken to be the first one is proved.
- `abs_hull`: finite least absolute hulls. `other_facts`: see 1.2.
- Idea: if x, y in A are not tight, some z in A is a witness. If z is not the stop, x, z are not tight and have the same stop; go on with z. This ends, since the points go down.

**`RoadCrossRootMainBenchRpcTyp`**
- `cut_iff`: a finite increasing tuple is `Cl`-closed iff each of its pieces, seen from its first point, is determined. `cut_largest`: hence each class of determined tuples that is kept by such cuts consists of closed tuples.
- `det_of_steps`, `join_exp`: two lists of exponents in the same order are taken to one list by two strictly increasing maps; these give the two embeddings. `pair_det`: a pair (0, y) that is not tight has the type of (0, 2) and of (0, 3), and an embedding keeps the number of terms of the normal form (`emb_len`), so it cannot meet both.

**`RoadCrossRootMainBenchRpcTwo`: `Cl` is not the least and not the only one**
- `Fam α`: the finite closed sets with 0, and the sets {0, w, w·2, w·4}, w = ω^e. `two_inter`, `two_hull` (finite least hulls), `two_emb` (kept by embeddings), `two_det` (all members determined).
- `two_smaller`: the hull of {0, 4} there lacks 3, which is in every closed set with 0 and 4. In {0, 1, 2, 4} the type says that 4 − 2 = 2 − 0 is two equal steps. Seen from 2 the piece (0, 2) has lost this; hence the cuts in (B).

**`RoadCrossRootMainBenchRpcDet`: with S**
- `mul_det`: for ω·ξ every closed tuple is determined. Idea (`exp_fix`): "no value" gives the exponent 0, S x = y gives exponent + 1, so the type gives all finite exponents, and tells that the others are infinite; the maps of `join_exp` can be the identity below ω.
- `named_det`, `mul_other`: enough is that each exponent ≠ 0 is named once. {0, 1, ω, ω², ω²+ω} is such a set without ω + 1.
- `add_undet`: β > 0, e = log β, world above ω^(e+2) + ω^(e+1). The closed triples (0, ω^(e+1), ω^(e+1) + 1) and (0, ω^(e+2), ω^(e+2) + ω^(e+1)) have one type and do not meet: an embedding fixes β = S 0, so it takes the exponent 0 to at most e, and e + 1 to at least e + 1.
- `sq_undet`: ω²·ξ, worlds above ω: (0, 1) and (0, ω). Neither 1 nor ω is a value, and embeddings fix both.
- Adding S 0 = β to the closed sets is not enough [hand]: for β = ω² the sets {0, 1, ω², ω³} and {0, ω, ω², ω³} have one type. One would have to add ω^k for all k ≤ e, that is, constants for the points that embeddings fix.

**`RoadCrossRootMainBenchRpcMov`: stops with maps that respect ω·ξ**
- `emb_all`, `emb_infinite`: with the **embeddings** of `rep S` a closed set with 0 and y contains all n < y; so with y ≥ ω it is infinite. This is the hand argument of `audit-rep`, now a theorem.
- `mov_small`: with the **strictly increasing maps with σ(ω·x) = ω·σ(x)** {0, 1, 2, ω} is closed (world ω + 1): 1 is fixed when ω is, 2 is not. So for this reading the argument of `audit-rep` does not apply. `mul_emb_fix` is about embeddings.
- The sets fixed by all embeddings that fix the given points are no usable closure either: by `mul_emb_fix` they contain all points below ω^ω.

## 3. Answer 2: iteration (`RoadCrossRootMainBenchRpcIts`)

| for `nmv`/`fam S` | for `rep S` | same answer? |
|---|---|---|
| `takes_iff` | used as it is | yes |
| `its_copy`, `its_same` | `its_copyE`, `its_sameE` | yes |
| `its_maps` | `its_mapsE`: iff σ is an embedding of `rep S` | yes |
| `its_self`: iff S 0 = 0 | `its_selfE`: iff **S x = x for all x < α** | **no** |
| `above_conj`, `above_iff` | `above_conjE`, `above_iffE`: iff S β = β + S 0 | yes, if only values S z with z ≥ β count (`above_below`: for β + ξ the point β is the value of 0) |
| `two_same` | `two_sameE` | yes |
| `stage_patterns` | `stage_patternsE` | yes, with the same clause |

So the expectation "same answer as for `nmv`" was wrong at one place: the map given by S itself does not keep the richer patterns, not even for ω·ξ. The reason is plain: S y is always a value, y need not be one.
`two_sameE` and `stage_patternsE` need levels with a normal measure (a measurable cardinal); all other theorems of the module are about any system `Its`.

## 4. Answer 3: verdict on requirement 6

| part of decision 7 | state |
|---|---|
| closure defined from the intended structure | yes [Lean, `abs_iff`]: three facts about points, meaning unchanged. The choice of the three is a choice (1.2) |
| reason for it fixed beforehand | **no**: found afterwards |
| the calculus represents all its finite closed diagrams with the intended copies | yes [Lean, `closed_rep`] for β + ξ and ω·ξ |
| what restriction to finite observations preserves | [Lean, `closed_parts`], with the limit found by `audit-rep` and its repair `gen_parts` |
| the embeddings have a reason of their own | recovered from the patterns [Lean, `rep_recover`]. A closed set decides what they can do **only for ω·ξ** |
| independently specified calculus | partly: "x can go to z" knows nothing of S |

My view: for **S = ω·ξ** there is a good reason on both sides, except that it came late. For **S = β + ξ** the closure has the same reason, but the embeddings see points that closed sets do not name, so the case is weaker. The user decides.

## 5. Checks

- Official build (`tools/build.sh`): six modules, EXIT 0, 4213 jobs, no warning in them (`scratch/build-summary.log`).
- Axioms: 149 declarations, only `propext`, `Classical.choice`, `Quot.sound`; 40 main theorems printed (`scratch/AxRpc.lean`, `.log`).
- `leanchecker`: exit 0 on all six (`scratch/kernel-summary.log`). No `sorry`, no `native_decide`.
- Not empty: the counterexamples give their tuples; `mul_det` and `abs_iff` apply to every hull of `exists_hullE`; `emb_infinite` to the set of all points.
- No second reader yet. No existing module was changed. No safeguard stop. No claim of novelty; the literature was not searched for this target.

## 6. Suggested texts

**ROADMAP.md (short).** "`rep S`, closure (`rep-complete`, Lean, no second reader): a set is closed iff *zero*, *value of S* and *tight* mean the same inside it as in the world, for every strictly increasing S. The reason was found after the definition, and the three facts are a choice. For ω·ξ the type of a closed tuple decides what the embeddings can do with it; for β + ξ, every β > 0, and for ω²·ξ it does not. Without S, `Cl` is the largest class of such tuples that is kept by cuts at a stage, but not the least closure. Iteration: as for `nmv`, except that the map given by S keeps the richer patterns only if S is the identity. Requirement 6: open for the user."

**ROADMAP-DETAILS.md (full).** "`rep-complete` (modules `RoadCrossRootMainBenchRpc{Abs,Typ,Two,Det,Mov,Its}`; note in `lanes/main/agents-2026-12-23/rep-complete`). (1) `abs_iff`, `abs_witness`: `ClS S A` iff A is not empty and *zero*, *value* and *tight* are unchanged when the quantifier over points is restricted to A; A may be infinite. `other_facts`: 'there is a point between' and 'S x is a point' do change, so the list is a choice. 'x can go to z while y stays' still uses all strictly increasing maps and not S. (2) `cut_iff`, `cut_largest`: a finite tuple is `Cl`-closed iff each piece, seen from its first point, meets every tuple of its type. `two_*`: without the cuts there is a second family with finite hulls, kept by intersections and embeddings, all members determined, where the hull of {0, 4} is {0, 1, 2, 4}. (3) With S: `mul_det` (ω·ξ: closed tuples are determined), `mul_other` (not only they), `add_undet` (β + ξ, every β > 0: false in all worlds above ω^(e+2) + ω^(e+1), e = log β), `sq_undet` (ω²·ξ: false in all worlds above ω). (4) Stops with maps that respect ω·ξ: with embeddings closed sets around {0, y}, y ≥ ω, are infinite (`emb_infinite`); with strictly increasing maps that commute with ω·ξ, {0, 1, 2, ω} is closed in the world ω + 1 (`mov_small`); whether all hulls are finite there is open. (5) Iteration: `its_copyE`, `its_sameE`, `its_mapsE`, `above_iffE`, `two_sameE`, `stage_patternsE` as for `nmv`, the values above β counted from β on; `its_selfE`: the map given by S keeps the patterns iff S x = x below α. Lean, three standard axioms, leanchecker; no second reader."

## 7. Next target

1. A second reader for `abs_iff`, `mul_det` and `add_undet`: are `Absolute`, `TypeEqS` and `Meet` the right readings of the words?
2. The question (1.7) whether strictly increasing maps that respect ω·ξ give finite hulls. If so, this closure is defined from order and S together, which would remove 1.3 for ω·ξ.
