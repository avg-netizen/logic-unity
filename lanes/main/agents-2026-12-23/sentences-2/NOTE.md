# sentences-2: the rest of the level as sentences; second reading of `named-models`; its equivalences as sentences

24 December 2026, Claude (Opus 5.6), subagent. New modules: `RoadWeakBaseSenClo`, `RoadWeakBaseSenNam`. Changed: two comments in `RoadWeakBaseSynDef`. Grades: [Lean] in a library module, [hand], [read] by reading. The reader of part 2 is not the author of `RoadWeakBaseNam*`, but the same model.

## 1. Errors

None in the seven definitions or in the three theorems. In texts:

1. "One comparing function to IΣ⁰₂" is too short. `CmpB` says: for each well-order and each β there is a set. It does not give one set for all orders, as `cmpX` does for `clos`.
2. `ROADMAP.md`, row `rep S`: "ω·ξ adds none [hand]" leaves out the condition that the worlds are given so that the map exists on the names. Over all infinite well-orders this existence is equivalent to ACA₀. A full stop is also missing before "Strength".

## 2. Weak or missing

1. **Not in `fullSent`, but proved in every model**: a copy with given seeds (`closed_of_ax`), one function to all least copies along ω (`can_fun`), patterns without a least copy along ω (`no_least_all`).
2. **Not proved in the models at all**: minimal copies of patterns that are not closed (`clos_names` is about worlds of ordinals only); the order type of the names. Points of iterates do not occur, and programs only as sets of the model. That the notions are the usual ones on ℕ is a theorem outside the sentences (`RoadWeakBaseCltTrue`).
3. **Closed supersets for β + ξ**: that every finite set of names lies in a `ClosedB` tuple in every model is not in Lean, only [hand] (`named-strength`). So `LeaB` and `CmpB` speak about closed tuples, and nothing in Lean says there that these reach all finite sets.
4. **Abstract patterns and `CmpB`**: see section 4. One direction is [hand].
5. The derivations exist by `prv_iff`. None is written down, and this proof is not one inside RCA₀.
6. Nobody but me has read the new formulas. Each has a theorem that says what it means in a model.

## 3. The level: `RoadWeakBaseSenClo` [Lean]

`full_prv : Prv RCA fullSent`. `fullSent` is the conjunction of the seven parts of `levelSent` and these eight. All but the last two are about names over an arbitrary linear order (`sameX`: over any two); `shiftX` needs no order, `fewX` no names.

| Sentence | Says | From |
|---|---|---|
| `closedX` | the entries of an increasing tuple of names are closed iff the tuple is a copy of a datum | `rep_names` |
| `hullX` | every finite sequence of names lies in a copy of a datum, and each seed in the copy occurs in the given names | `hull`, `ax_of_closed` |
| `sameX` | copies over two orders have the same datum iff lengths and relations agree | `iso_names` |
| `setX` | two copies with the same entries are equal, with the same datum | `uniq_names` |
| `occsX` | the data with a copy form a set | `More.occ_set` |
| `goodX` | every datum with a copy has a least copy iff for each m: if there is an increasing m-tuple, there is a least one | `good_iff_least` |
| `shiftX` | if G is on all names the shift by F and by F′, then F = F′ on the order | `shift_uniq` |
| `fewX` | the data with n places are bounded, for each n | `few`, new |

I would call this "the level of closed sets, for names, except the points of section 2, items 1 and 2", not "all of it".

## 4. Second reading of `named-models` [read, where nothing else is said]

| Definition | Verdict |
|---|---|
| `ClosedB` | right: 0, stops, preimages under β + ξ. A stop is asked only for x < y, since the difference must not be empty. On ℕ: `closedB_true` |
| `CopB` | right: order, 0, easier, tight, graph of the map, being a value. The last clause is what `rep S` has beyond `nmv`. On ℕ: `copB_true` |
| `LeastB`, `LeaB` | right: least at every place, among all copies in the same world; every well-order, every β, every closed tuple |
| `CmpB` | right, with the order of quantifiers as in section 1. `F` decides < and >, so also = |
| `ISig2` | the usual induction for ∃y ∀z θ, θ bounded, with parameters of both sorts. Now also [Lean]: `is2_iff`, the scheme of formulas has the same models |
| `MulF` | right: into the names, respects sums and order, and its values are the names in which no exponent is the first element. On ℕ this is ω·ξ (`mul_true`); in every model there is at most one such map along a well-order [hand]. The hypothesis "increasing tuples of every length" is needed: over a finite order with an element no such map exists [hand] |

**Nonstandard lengths.** The length of the tuple, the number of terms of β and the places are elements of the model everywhere; no definition uses a standard number except 0 and 1. The relations are the arithmetical ones. That they agree with the definitions by moving maps is proved on ℕ only.

**"A pattern is given by a closed tuple of the same world":**

- `lea_iff`: harmless. If c is a copy of y, then y and c have the same copies and the same least copy (`copB_class`, `leastB_class` [Lean, new]). So a pattern with a copy in the world may be replaced by that copy.
- `cmp_iff`: with abstract patterns, the set for patterns gives the set for tuples, so IΣ⁰₂ [hand]. Conversely the set for abstract patterns needs a decision which patterns occur; that is row 6 of `named-strength`, IΣ⁰₂ again [hand]. So harmless, but the second step is not in Lean.
- `ca_iff_mul`: no patterns occur.

## 5. The equivalences as sentences: `RoadWeakBaseSenNam` [Lean]

Formulas for the notions, each with a theorem: `sat_eas`, `sat_tig`, `sat_val`, `sat_stop`, `sat_closedB`, `sat_copB`, `sat_leastB`, `sat_mulF`; sentences with `tru_leaB`, `tru_cmpB`, `tru_isig`, `tru_mul`.

| Derivable in RCA₀ | Theorem | With the scheme |
|---|---|---|
| `collSent` ⟺ "for every well-order and every β every closed tuple has a least copy" | `lea_prv` | `lea_prv_bs2`, `bs2_prv_lea` |
| `isigSent` ⟺ "for every well-order and every β there is a set that compares the entries of least copies of closed tuples" | `cmp_prv` | `cmp_prv_is2`, `is2_prv_cmp` |
| `rangeSent` ⟺ "for every infinite well-order there is a function that is ω·ξ on the names" | `mul_prv` | `mul_prv_aca`, `aca_prv_mul` |

`collSent`, `isigSent`, `rangeSent` are BΣ⁰₂, IΣ⁰₂ and arithmetical comprehension as one sentence each, for one formula with a set parameter. New for IΣ⁰₂: `IS2`, `is2_iff`, `is2_isig`, `isig_prv`, `is2_prv_isig`. No statement on independence or consistency strength is made.

## 6. Corrections

Each old text occurs once in the committed file (`scratch/count.log`). The name check of the stage 3 page then needs `RoadWeakBaseSenClo` and `RoadWeakBaseSenNam`. The dagger is taken from `ca_iff_mul`, `lea_iff`, `cmp_iff` because of section 4; the new names have one.

**`ROADMAP.md`**

Old:
> (`mul_rigid`) Strength over RCA₀ [N:named-strength, N:named-models]: ω·ξ adds none [hand]; for β + ξ, all β together, "each pattern with a copy has a least one" is equivalent to BΣ⁰₂ and one comparing function to IΣ⁰₂ [Lean, in every model, `lea_iff`, `cmp_iff`; definitions not audited];

New:
> (`mul_rigid`). Strength over RCA₀ [N:named-strength, N:named-models, N:sentences-2]: ω·ξ adds none if the worlds are given so that the map exists on the names [hand]; that it exists on the names over every infinite well-order is equivalent to ACA₀; for β + ξ, all β together, "every closed tuple has a least copy" is equivalent to BΣ⁰₂, and "for each well-order and each β one set compares all least copies" to IΣ⁰₂ [Lean: each equivalence is a sentence derivable in RCA₀, `mul_prv`, `lea_prv`, `cmp_prv`; definitions of the notions: second reader N:sentences-2; the sentences not audited];

**`ROADMAP.md`**

Old:
> The representation theorem itself (closed = copy of a datum) is not in that sentence; it is derivable as a second one [Lean in scratch only, N:audit-sentences].

New:
> A longer sentence, also derivable, has eight more parts: the representation theorem (closed = copy of a datum), closed supersets without new seeds, same datum iff isomorphic, one copy for each finite set, the data that occur form a set, least copies exactly along good orders, uniqueness of the shift, finitely many data of each size (`full_prv`) [Lean, not audited, N:sentences-2]. Not in it: a copy with given seeds, minimal copies of patterns that are not closed, the order type of the names, points of iterates.

**`ROADMAP-DETAILS.md`**

Old:
> `lanes/main/agents-2026-12-23/named-models/NOTE.md`; the definitions in these modules are not audited].

New:
> `lanes/main/agents-2026-12-23/named-models/NOTE.md`; the seven definitions in these modules have a second reader, `lanes/main/agents-2026-12-23/sentences-2/NOTE.md`].

**`ROADMAP-DETAILS.md`**

Old:
> one set that compares all least copies iff IΣ⁰₂ (`cmp_iff`). There a pattern is given by a closed tuple; on ℕ closed tuples and copies are those of `rep S` (`closedB_true`, `copB_true`).

New:
> for each well-order and each β one set that compares all least copies, iff IΣ⁰₂ (`cmp_iff`). These two and `ca_iff_mul` are also single sentences derivable in RCA₀ (`lea_prv`, `cmp_prv`, `mul_prv`), with BΣ⁰₂, IΣ⁰₂ and ACA₀ as one sentence each; the forms with the schemes are derivable, too (`lea_prv_bs2`, `bs2_prv_lea`, `cmp_prv_is2`, `is2_prv_cmp`, `mul_prv_aca`, `aca_prv_mul`) [Lean, `RoadWeakBaseSenNam`, not audited]. As for `clos`, the derivations exist by the completeness theorem and are not written down. There a pattern is given by a closed tuple of the same world; on ℕ closed tuples and copies are those of `rep S` (`closedB_true`, `copB_true`). For least copies this is no restriction, since a tuple and a copy of it have the same copies (`copB_class`, `leastB_class`); for one comparing set with patterns as abstract data one also has to decide which patterns occur, and that step is [hand].

**`ROADMAP-DETAILS.md`**

Old:
> below ACA₀; these statements as sentences, which would give derivability by `Syn.rca_prv`; the exact strength

New:
> below ACA₀; in Lean, that finite sets of names have finite closed supersets for β + ξ in every model; the exact strength

**`ROADMAP-DETAILS.md`**

Old:
> least copies exist exactly along good orders; the first of these is derivable as a sentence of its own, in scratch of `audit-sentences`)

New:
> least copies exist exactly along good orders; these four, and `iso_names`, `uniq_names`, the set of the data that occur, and a bound for the data of each size, are in a longer sentence, `fullSent`, derivable by `full_prv` [Lean, `RoadWeakBaseSenClo`, not audited, `lanes/main/agents-2026-12-23/sentences-2/NOTE.md`]; a copy with given seeds (`closed_of_ax`) is in neither)

**`lanes/main/stage-3/EXPOSITION.md`**

Old:
> [`WeakBase.Syn.level_prv`]; that the copies are exactly the closed sets is not part of it.

New:
> [`WeakBase.Syn.level_prv`]. So is a longer one, which also says that the copies are exactly the closed sets, that no new seeds are needed, that least copies of all patterns that occur exist exactly along good orders, and that the shift is unique [`WeakBase.Syn.full_prv`†].

**`lanes/main/stage-3/EXPOSITION.md`**

Old:
> is equivalent to ACA₀ [`WeakBase.ca_iff_mul`†]. For β + ξ, all β together, least copies are equivalent to BΣ⁰₂ and one comparing function to IΣ⁰₂ [`WeakBase.lea_iff`†, `WeakBase.cmp_iff`†], in every model of RCA₀.

New:
> is equivalent to ACA₀ [`WeakBase.ca_iff_mul`]. For β + ξ, all β together, least copies are equivalent to BΣ⁰₂, and one comparing set for each order and each β to IΣ⁰₂ [`WeakBase.lea_iff`, `WeakBase.cmp_iff`]. This holds in every model of RCA₀, and each of the three equivalences is a sentence derivable from its axioms [`WeakBase.Syn.mul_prv`†, `WeakBase.Syn.lea_prv`†, `WeakBase.Syn.cmp_prv`†]. Here a pattern is given by a closed tuple of the same world.

**`lanes/main/stage-3/STATE.md`**

Old:
> and, without the representation theorem `rep_names`, as sentences of second-order arithmetic (`formal-sentence`, second reader `audit-sentences`);

New:
> and as sentences of second-order arithmetic (`formal-sentence`, second reader `audit-sentences`; the representation theorem and seven more parts in `sentences-2`, not audited);

**`lanes/main/stage-3/STATE.md`**

Old:
> three equivalences in Lean in every model of RCA₀ in `named-models`, definitions not audited, not yet as sentences;

New:
> three equivalences in Lean in every model of RCA₀ in `named-models`, definitions read a second time and equivalences derivable as sentences in `sentences-2`, the sentences not audited;

Done by me: the two comments in the header of `RoadWeakBaseSynDef`.

## 7. Checks

- Official build of both modules and of all `RoadWeakBase{Syn,Drv}*` that depend on `SynDef`: no error, no warning in the new modules (`scratch/build-summary.log`). `SenClo` was built a second time after a change in its header.
- Axioms: 119 declarations, only propext, Classical.choice, Quot.sound (`scratch/AxSen.log`). No `sorry`, no `native_decide`, no large cardinal in any hypothesis.
- `leanchecker` on `SenClo`, `SenNam`, `SynDef`: exit 0 (`scratch/kernel-summary.log`).
- Not checked: the proofs of `named-models` (only definitions and statements read); rows 1 to 4 and 7 to 9 of `named-strength`; the statements marked [hand] above.
