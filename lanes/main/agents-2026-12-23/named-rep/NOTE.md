# named-rep: a representation theorem for the level with one named map

Date 2026-12-24. Continues `../named-mover/NOTE.md` (level `nmv`, closure `ClS`) and `../mover-rep/NOTE.md`. Modules in `lean/LogicUnity/CrossRepo/`: `RoadCrossRootMainBenchNrp{Def,Min,Add,Mul,Ext}.lean`, namespace `MainBenchMrp`. All maps are maps of the indices.

**Answer.** For S = ξ ↦ β + ξ, **every ordinal β**, and for S = ξ ↦ ω·ξ, the representation theorem holds with the closure of section 1, which was committed before the proofs (`3342617`) and not changed. The patterns of `nmv` do not fit; the richer patterns of the new level `rep S` also say which places are values of S. The five parts still hold (`add_passes`, `mul_passes`). Summary theorems: `closed_rep`, `closed_parts`. This gives the second way of decision 7 for `rep S` with these S, not for `nmv` itself.

## Weak, missing, open

1. **It is a new level, not `nmv`.** `nmv` keeps its gap: its patterns cannot say that y is not a value of S. "Passes" for `rep S` is proved only for β + ξ and ω·ξ. For the other maps of `nmv` (any computable h) open are: the programs, already for β = 0; least copies if β ≠ 0 and h is not the identity. With both, "y is not a value" is no longer kept by the minimum in an evident way, and I expect that least copies can fail [conj].
2. **Three of the five clauses are nearly automatic.** "Copies = finite closed sets", "one pattern iff isomorphic" and "maps that keep copies = embeddings" hold for *every* strictly increasing S (`rep_closed`, `rep_iso`, `rep_recover`), also for S that is not computable. The reason is that a pattern lists the whole type. See section 4.
3. **Below ω^ω the level for ω·ξ is rigid**: each pattern has at most one copy (`mul_rigid`), and every embedding fixes these points (`mul_emb_fix`). There a pattern is only another way to write down a set.
4. **S is not an embedding of its own closed sets** (`mul_self_not`, `add_self_not`): 1 is not a value of ω·ξ, but ω is; β + ξ moves 0. So the theorem does not say that S is a symmetry of the closed structures.
5. **The stops are one closure among several** (lane `closure-fixed`). Section 1 takes them over and gives no new reason.
6. **Closed sets have no bound in the number of points they come from**: a closed set for ω·ξ with ω^n has at least n + 2 points (`mul_hull_big`); for 1 + ξ the same happens with n [hand].
7. The restriction theorem gives a finite list for each property but no bound and no program for the list.
8. The programs depend on β, and for occurrence on the world: they use a finite table of codes for the exponents of both. They were not run.
9. `Types` and `Omit` fail because of 0 (`rep_not_types`, `rep_not_omit`).
10. Nothing about iterates of a measure, no strength bounds, no use in a proof, no second reader, no comparison with the literature, no novelty claimed. No large cardinal is used.

## 1. The closure, written before the proofs

Written 2026-12-24 00:47 CST and committed before any Lean file of this lane exists. Later changes are listed at the end of this section, with their time.

**The structure.** A strictly increasing map S of the ordinals (a map of the indices) is fixed. The world α is the set of ordinals below α with the order, the point 0, and S as a partial map: S x = y counts when x and y are below α. The moving maps of the order give the relations `Easier` and `Tight` and the stops of `mover-rep`.

**Definition.** A set A of points of α is *closed* if
1. 0 is in A;
2. for x < y in A the stop between x and y is in A, that is, the first point to which no mover can take x while y stays;
3. if y is in A and y = S x, then x is in A.

This is `ClS` of `named-mover`. Patterns are not mentioned.

**Why 3, and not closure under S.**
- *Carlson's definition.* For a structure with partial functions he calls an element decomposable if it is a value of a function at smaller elements, and a set B closed if every element of B that is decomposable in the structure is a value at smaller elements **of B** (arXiv 1603.02100, section 1; read in the lane `closed-sets`, which quotes it; I did not read it again). Take S as the function. If y = S x and x < y, then y is decomposable, and because S is one-to-one, x is its only decomposition. If x = y nothing is asked. So 3 is his condition for this structure, word for word. The project already uses it for sums (`clos false`).
- *Images can leave the world, preimages cannot.* x ≤ S x for every strictly increasing S. So 3 speaks of the same points in α and in every longer world, and whether a set is closed does not depend on the world. Closure under S would depend on it, and by `app_fixed` no finite set with a point that moves is closed under S.
- *What it means.* "y is a value of S" is a statement with a quantifier over all points. For a closed set it can be decided inside the set.
- *An example.* For S x = ω·x condition 3 says: with ω·x also x. That is the closure under factors of `clos true`, for one factor. For S x = β + x it says: with β + x also the remainder x.

**Why 2.** Taken over from `mover-rep`. The lane `closure-fixed` has shown that it is one of several natural closures for moving maps. This objection stays, and nothing here answers it.

**Why 1.** 0 is the least index and a constant; `clos` also asks for its constants. With 0 and the stops, a set contains with y all partial sums of the normal form of y.

**The other candidate**, 1 and 2 without 3 (`Cl` with 0). It says nothing about S, so for a level that names S it is a closure for the wrong structure. Decision: 1, 2 and 3.

**Embeddings, also fixed now.** A map g from the points of α to those of β is an embedding if it is an embedding of `mrp` (`Scales`), takes 0 to 0, takes S x = y to S (g x) = g y, and takes points that are not values of S to points that are not values. Reason: these are the maps that keep the relations of the structure and Carlson's distinction between decomposable and indecomposable points; so the image of a closed set is closed.

**What a pattern has to say.** The type of a closed set for order, `Easier`, `Tight`, the graph of S, and "is a value of S". The present patterns of `nmv` cannot say S x ≠ y and cannot say that y is not a value. So I expect to need richer patterns, and least copies have to be proved again.

**Later changes:** none. Two consequences found afterwards: finite sets have finite least closed supersets for every strictly increasing S, not only for maps with a rule on exponents (`exists_hullE`); and a closed set for ω·ξ contains with y also the largest x with ω·x ≤ y (`clS_floor`), for β + ξ likewise (`clS_floor_add`). So the variant "close under the inverse of S, rounded down" gives nothing new for these maps.

## 2. The theorem

**Patterns.** `rep S` has the same patterns as `nmv` (steps, sizes, a list G of pairs of places), read differently: a copy has S(x i) = x j for the pairs in G, and if x j is a value of S then G has a pair (i, j). For closed sets G is then the whole graph of S on the set (`copyE_iff`).

**For every strictly increasing S of the ordinals** (no condition on computability):

| statement | name |
|---|---|
| each finite set has a finite least closed superset, not above the set | `exists_hullE` |
| closed is the same in all worlds | `clS_up` |
| the copies are exactly the finite closed sets, and the empty set | `rep_closed` |
| two closed sets, in any two worlds, are copies of one pattern iff isomorphic for order, `Easier`, `Tight`, S | `rep_iso` |
| maps that keep copies = embeddings; they take closed sets to isomorphic closed sets | `rep_recover`, `emb_closed` |
| each finite set lies in a copy, and the pattern settles all its patterns (`Lies`) | `rep_lies` |
| `Types` for closed sets, `Few`, `Common` | `rep_types_closed`, `rep_few`, `rep_common` |
| all worlds agree iff there are least copies | `rep_agree_iff` |

`Lies` fails for `nmv` with ω·ξ (`mul_not_lies`); the richer patterns repair this.

**Least copies**: for all β + ξ (`minC_add`), and for all maps ω^a + ω^c + … ↦ ω^(H a) + ω^(H c) + … with H any strictly increasing map of the ordinals (`minC_lift`), through `rep_least`.

**Five parts**: `add_passes` (every ordinal β), `mul_passes`.

**Embeddings.** Each strictly increasing map K of the exponents that commutes with H and takes non-values of H to non-values gives an embedding (`lift_emb`). For ω·ξ all embeddings are the identity below ω^ω, and there is one that takes ω^ω to ω^(ω+1) (`mul_moves`).

**Restriction to m arbitrary points, m ≥ 1.** Each tuple has a type: the pattern of its least closed superset and its places there (`exists_type`). Let Φ be a property of m points that depends only on such types (`hasType_inv`: each type is such a property). Then there is one finite list of (pattern, places), the same for all worlds, such that (`rep_parts`, for the two kinds of maps `closed_parts`)
- these parts of any copy have Φ;
- in every world the minimal tuples with Φ are exactly these parts of least copies;
- below every tuple with Φ there is such a part.

This needs least copies, finite closed supersets that do not go above the set, and that antichains of m-tuples of ordinals are finite. Not kept: that the points themselves form a closed set.

## 3. β + ξ for every β

Done: `add_passes` has no bound on β. The stop at ω^ω in `nmv` came from the codes, not from the matter. The finitely many exponents of β are written as ω·Q i + n with Q strictly increasing, Q 0 = 0; the order of the codes (i, n) is lexicographic whatever Q is (`ph_lt`). The least copy takes each exponent as small as its lower bounds allow (`grd_least`), and all of them have the form ω·Q i + n. So the shift ξ ↦ β + ξ of each stage β of an iterate is covered, as a map of indices; nothing is proved here about the iterates.

## 4. What the theorem does not give, and whether it is trivial

**The objection.** "The pattern is a list of all facts about the set, so of course it determines the set up to isomorphism."
- For `rep_closed`, `rep_iso`, `rep_recover` this is largely right, as weak point 2 says. What remains there: `Easier` and `Tight` are defined by moving maps, not by normal forms, and that finitely many facts of this kind suffice is the theorem of `mover-rep`. The same objection meets `mrp_rep` and `clos_rep`.
- Not covered by the objection: finite closed supersets, least copies, the programs, and with them the restriction theorem. They are statements about S.

**How much does S add?**
- *ω·ξ.* In a copy the finite exponents are 0, 1, …, c − 1, and an exponent is infinite iff its place is a fixed point (`mul_fixed`, `mul_loop`). So a pattern is a pattern of `mrp` plus the number c; S is the identity on the infinite exponents [hand]. This is little.
- *β + ξ.* S x = x iff x ≥ β·ω. From there on the level is `mrp`. Below, S y is a first part of the normal form of β followed by the terms of y; so S adds the finitely many exponents of β as constants [hand]. For stage shifts one would not expect more.

**Compared with others.**

| | stage 0 | `clos` | `rep S`, these S |
|---|---|---|---|
| `Types`, `Few` for all finite sets | both | finished by `clos_rep`, not by these | only `Few` |
| patterns say | order | sums, a closure on both sides | order, sizes of steps, one map with one argument |
| pattern class | all finite orders | defined with a search for a copy | a decidable check of the data (`GoodN`); whether a copy exists is a separate test |
| copies below ω^ω | many | not examined here | ω·ξ: at most one per pattern |

In my judgement the level is above stage 0, because its closed sets are not arbitrary finite sets and S adds conditions on the copies, and below `clos`, which has an operation with two arguments.

**Not given.** Why stops are the right closure; other maps S; several maps at once; anything about measures, iteration, strength, or a use in a proof.

## 5. Proof ideas

- `exists_hullE`: collect below y all partial sums of its normal form and the preimage of y, and go on by induction on y. Each point adds finitely many smaller points.
- `minC_lift`: if a place is not a value, then some term of its normal form is not in the range of H *in all copies at once* (`root_term`). Induction on the length of the normal form: its first parts are earlier places (`lnorm_prefix`). The minimum of two copies keeps such a term out of the range. For β + ξ, "not a value" means y < β, which goes down.
- `mul_fixed`: the exponent of each step is the last term of some place (`last_place`). If it is not 0, the place is a value, so the exponent has a predecessor among the exponents. So the finite ones have no gap.
- `rep_parts`: take a world in which all patterns that occur anywhere have a copy (there are countably many patterns). The minimal tuples there are finitely many. Each is a part of a least copy, and least copies are the same in all worlds.

## 6. Checks

Official build of the five modules: EXIT 0, 4048 jobs, no warning in them (`scratch/build-summary.log`). Axioms: 156 declarations, only propext, Classical.choice, Quot.sound; 55 theorems printed (`scratch/AxNrp.lean`, `.log`). `leanchecker`: exit 0 for all modules (`scratch/kernel-summary.log`). No `sorry`, no `native_decide`. The hypotheses are met: `Shift S` by the two kinds of maps, the property Φ by every type.

## 7. Suggested texts

**ROADMAP.md, table row:**

| `rep S`: order, 0 and one named map S, S = β + ξ (every ordinal β) or ω·ξ; patterns also say which points are values of S | yes, `add_passes`, `mul_passes` [Lean, not audited] | representation theorem `closed_rep`, restriction `closed_parts` [Lean, not audited]; closure (0, stops, preimages of S) fixed before the proofs. `Few` and `Lies` hold, `Types` fails. For ω·ξ each pattern has at most one copy below ω^ω (`mul_rigid`) | N:named-rep |

In the row of `nmv`, in place of "the representation theorem is not complete (lane `named-rep`)": "its patterns cannot say that a point is not a value of S; the richer level `rep S` has the theorem for β + ξ and ω·ξ".

**ROADMAP-DETAILS.md:**

**Closed sets for one named map (`rep S`)** [Lean, not audited; `lanes/main/agents-2026-12-23/named-rep/NOTE.md`]. A set of points is closed if it contains 0, the stops between its points, and with S x also x. The last condition is Carlson's closedness for the function S; it was fixed before the proofs. The patterns of `nmv` cannot say that y is not a value of S, so `rep S` reads the list of pairs as complete: a place without a pair is not a value. For every strictly increasing S finite sets have finite closed supersets (`exists_hullE`), the copies are exactly the finite closed sets (`rep_closed`), two of them are copies of one pattern iff isomorphic (`rep_iso`), the maps that keep copies are the embeddings (`rep_recover`), and `Lies`, `Few`, `Common` hold. These clauses are nearly automatic, since a pattern lists the whole type. Least copies exist for β + ξ, every ordinal β, and for every strictly increasing map of the exponents (`minC_add`, `minC_lift`). The five parts are proved for β + ξ, every β (`add_passes`), so for all stage shifts as maps of indices, and for ω·ξ (`mul_passes`). Restriction: for a property of m points that depends only on the type of their closed superset there is one finite list of parts of patterns, for all worlds, whose least copies give exactly the minimal tuples (`closed_parts`). Limits: ω·ξ is rigid below ω^ω (`mul_rigid`, `mul_emb_fix`); S is not an embedding of its own level; from β·ω on β + ξ is the identity; stops are one closure among several; `Types` and `Omit` fail because of 0; other maps of the exponents are open; nothing about iteration, strength or use.

## 8. Next target

A second reader for `closed_rep` and `closed_parts`, above all for section 1 and for the question whether decision 7 accepts a closure that contains the stops. After that, one of: whether least copies fail for β + (rule on exponents) with exact patterns; or what `rep` of the stage shifts says about an iterate of one normal measure, which is where β + ξ comes from.
