# list-names: the finite lists on ℕ, the patterns for β + ξ as one set, `Lies` and `Few`

24 December 2026, Claude (Opus 5.6), subagent. Task: points 1, 3 and 5 of `../omega-rest/NOTE.md`. Four modules `lean/LogicUnity/CrossRepo/RoadWeakBaseLsn{List,Pat,Lie,Sen}.lean`, namespace `WeakBase.Lsn`. Nobody but the author has read them.

**Answer.**

* (a) On ℕ, `ResB` and `ResM` for each number m ≥ 1 of points, and `RebB`, follow from `closed_parts`. The list of types is computed from its list of pairs (P, σ): take the type of the places σ of a least copy of P. For ω·ξ one list serves for all worlds with names; for β + ξ one list serves for all well-orders in which the ordinal β has a name.
* (b) The patterns for β + ξ, all β together, are one set of the model. There is a bound for β₀: in a closed tuple with n members only the first n terms of β count, and the exponents can be replaced by numbers ≤ pair(n, n).
* (c) `Lies` and `Few` hold in every model of RCA₀, for both maps, over linear orders.
* (b) and (c) are also derivable sentences.

## 1. Weak points and what is missing

1. **One direction only.** From `closed_parts` come the lists of the models. The other direction, `closed_parts` from `ResM` or `RebB`, is not stated; it could give `closed_parts` only for the worlds with names.
2. **Which worlds.** ω^(ω + κ) for ω·ξ and ω^κ with β < ω^κ for β + ξ, κ countable, as in `../audit-combined-19/NOTE.md`.
3. **This is no new proof of the strength.** `closed_parts` is proved in Lean's own logic. `resB_nat`, `resM_nat` and `rebB_nat` say that the statements of the models are true on ℕ and are cases of the theorem on ordinals.
4. `ResB` and `ResM` are shown for m ≠ 0. For `RebB`, which contains m = 0, that case is done by hand in the proof (`rebAt_zero`); it does not use `closed_parts`.
5. **`no_common` and one list for one β.** `Ref.no_common` says that there is no common list for two well-orders and one *name* β. In its example the name stands for ω^0 over {2} and for ω² over ω. For one *ordinal* β there is a common list on ℕ (`rebB_lists`). The two do not contradict each other, but the page says "for one β", which can be read as the ordinal. A text is suggested below. In the models nothing is shown on a common list for β "of the same value".
6. **`LookM`, `LookB` are not compared with `Same`** of the levels on ℕ. They speak about all lists u of places and all data Q, `Same` about all patterns q and all maps u of places. With `copM_true` and `datB_true` this should be routine *(hand)*. (Added 24 December: done, `Lok.lookM_true`, `Lok.lookB_true`, `../look-std/NOTE.md`; the question of section 6 is answered there, too.)
7. `Few` counts data. The patterns of `rep S` repeat (`many_patterns`), so `Few` there is "finitely many up to having the same copies". In the models the datum is unique for a tuple, so no "up to" is needed.
8. The bound for β₀ is not sharp, and no size of the lists is stated.
9. The derivations in RCA₀ exist by the completeness theorem. They are not written down.

## 2. Argument

**(a)** Let Θ be a set of types and Φ the property "the type is in Θ". By `partsM_true` and `partsB_true` Φ is a property as in `closed_parts`, with the same minimal tuples. Let T be the finite set of pairs from `closed_parts`, and Λ the set of the types of σ of least copies of P, for (P, σ) in T.

*Λ is finite.* A least copy of P in a world is least in every larger world, and two worlds are comparable. So the ordinals of the least copy do not depend on the world (`least_val`), and each pair gives at most one type.

*Λ ⊆ Θ*, since the tuples of T have the property Φ.

*A minimal tuple s is least of a type in Λ.* It is c ∘ σ for a least copy c and (P, σ) in T; let t be its type, given by the pattern Q of the least closed set around s, with places τ. The least copy d of Q gives a tuple d ∘ τ of the same type, so in Φ, and it is below s at each place. As s is minimal, they are equal.

*A least tuple of a type in Λ is minimal.* The type comes from a tuple s₀ in some world. There s₀ is minimal, so by the last paragraph least of its type. The least tuple s of this type in our world has the same ordinals. A smaller tuple with the property would lie below s₀ at each place, so it would exist in the other world, too.

*Below each tuple with the property* there is one c ∘ σ from T, which is minimal.

**(b)** *Cutting β.* Let y be closed for β + ξ with n members. It contains all beginnings of its members, so each member has fewer than n terms (`mem_len`). β + x = z means: z begins with the first k terms of β and goes on with x, where k is the first place at which the term of β is below the first term of x. If z has fewer than n terms, then k < n, and only the first n terms of β are used. "z is a value" is "z ≥ β" (`val_iff`), and comparing z with β uses only the terms up to the length of z. So β may be replaced by the sum of its first n terms: y stays closed and keeps its datum (`cut_ex`).

*Small numbers.* The members and the new β together have at most (n+1)² terms, so at most that many exponents. Replacing each exponent by its number in increasing order keeps closure and datum (`num_ex`).

*One set.* So "P is a pattern" is Σ⁰₁, "there are B and c", and Π⁰₁, "for each bound z for the names in question there are B and c below z". Hence the patterns are a set. The part "c is a closed tuple for B with the datum P" has to be bounded with B as a variable (`occ_sig`): "x is of the form β + ξ" is written as "not below β".

**(c)** *Lies.* Each list s of names lies in a closed tuple y. Let y′ be closed with the same datum, in any world, for β + ξ with any β′. Then the same facts hold at the same places. Take members of both at the places u. If those of y form a closed tuple with the datum Q, the places u increase, so the members of y′ increase, too; the facts at these places agree, so the datum is Q; and an increasing tuple with the datum of a closed one is closed (`two_closed`, `two_closedB`).

*Few.* A datum of an n-tuple is n with an increasing list of facts, which are numbers below a bound computed from n. Such lists are bounded. The patterns are a set by (b), or by `rep_mul` for ω·ξ, and a bounded part of a set can be listed.

## 3. Definitions

| Name | Place | Meaning |
|---|---|---|
| `Prs` | `List` 75 | a pattern with m places in it |
| `Conc` | `List` 77 | the conclusion of `closed_parts` for Φ and T, word for word |
| `Lst` | `List` 85 | the types of the places σ of least copies of P, in any world of the family, for (P, σ) in T |
| `BdN` | `Pat` 122 | a pair of numbers that bounds the names and the tuples in question for n members |
| `Sub` | `Lie` 28 | c lists the members of y at the places u |
| `LookM`, `LookB` | `Lie` 30, 32 | y and y′ in two worlds have the same length, and at the same places u they have closed tuples with the same data; for β + ξ with β and β′ |

## 4. Theorems

On ℕ:

| Theorem | Place | Content |
|---|---|---|
| `least_val` | `List` 50 | least copies of one pattern in two worlds have the same ordinals |
| `list_core` | `List` 98 | the list of types from the list of pairs, for a family of worlds `Sys` |
| `resM_lists` | `List` 173 | **ω·ξ: Φ and T as in `closed_parts` for the set Θ, and `Lst` of T serves for all worlds** |
| `rebB_lists` | `List` 183 | **β + ξ: the same, for all well-orders in which the ordinal β has a name** |
| `resM_nat`, `resB_nat`, `rebB_nat` | `List` 194, 218, 243 | **`ResM` and `ResB` for m ≠ 0, and `RebB`, on ℕ** |

In every model of RCA₀:

| Theorem | Place | Content |
|---|---|---|
| `cut_ex` | `Pat` 31 | β can be replaced by at most its first n terms, n the number of members |
| `num_ex` | `Pat` 77 | then the tuple and β by names over the numbers with at most n terms and exponents ≤ pair(n, n) |
| `patB_set` | `Pat` 173 | **the patterns for β + ξ are a set** |
| `rep_all` | `Pat` 186 | **one set O for all linear orders and all β: an increasing tuple is closed iff its datum is in O** |
| `lookM`, `lookB` | `Lie` 80, 70 | closed tuples with one datum look the same, in any two worlds |
| `lies_mul`, `lies_add` | `Lie` 96, 104 | **`Lies`**: a list of names lies in a closed tuple y, and all closed tuples with the datum of y look like y |
| `few_mul`, `few_add` | `Lie` 140, 149 | **`Few`**: for each n one number lists exactly the data of closed tuples with n members |

| Derivable in RCA₀ | Line | Content |
|---|---|---|
| `repS_prv` | `Sen` 95 | representation for β + ξ with one set |
| `liesM_prv`, `liesB_prv` | `Sen` 97, 100 | `Lies`, for ω·ξ and for β + ξ |
| `fewM_prv`, `fewB_prv` | `Sen` 103, 105 | `Few`, for ω·ξ and for β + ξ |

For each sentence a theorem `tru_…` in `Sen` says what it means in a model.

## 5. Checks

* Official build: completed, 4179 jobs, no warnings in the four modules (`scratch/official.log`, not committed).
* Axioms: `propext`, `Classical.choice`, `Quot.sound` for all 159 declarations (`scratch/Ax.lean`, `Ax.log`). No `sorry`, no `native_decide`.
* Kernel replay with leanchecker: four modules, all accepted (`scratch/kernel.log`).
* A second reader has to look at `Sub`, `LookM`, `LookB`, `Lst`, `Prs`, `Conc`, at the statements of `rep_all`, `few_mul`, `few_add`, `lies_mul`, `lies_add`, `resM_lists`, `rebB_lists`, and at the five sentences.

## 6. Next target, suggested

`Few` and `Lies` were the last notions of the row "representation" without a theorem in the models. Left for `rep S`: point 6 above, and whether in a model of RCA₀ + BΣ⁰₂ one list serves for all pairs (well-order, β) whose β have the same patterns with a copy. On ℕ `rebB_lists` gives this for β of the same value.

## 7. Suggested text

**ROADMAP.md**, row `rep S`. Old:

> and that one function to all least copies is equivalent to ACA₀ (`Omr.leaFM_prv`) [Lean, second reader audit-combined-19, N:omega-rest]

New:

> and that one function to all least copies is equivalent to ACA₀ (`Omr.leaFM_prv`) [Lean, second reader audit-combined-19, N:omega-rest]; also derivable, for both maps: `Lies` and `Few`, and representation for β + ξ with one set of patterns for all β (`Lsn.liesM_prv`, `liesB_prv`, `fewM_prv`, `fewB_prv`, `repS_prv`) [Lean, no second reader, N:list-names]

**ROADMAP-DETAILS.md**, "Strength of the level with one named map". Old:

> for β + ξ the datum has to be the datum of a closed tuple over the numbers, for some β₀, and no set is claimed (`Omr.rep_add`).

New:

> for β + ξ the datum has to be the datum of a closed tuple over the numbers, for some β₀ (`Omr.rep_add`), and these data are one set, the same for all linear orders and all β, since only the first n terms of β count for n members (`Lsn.patB_set`, `Lsn.rep_all`, `Lsn.repS_prv`) [this set: Lean, no second reader, `lanes/main/agents-2026-12-23/list-names/NOTE.md`].

**ROADMAP-DETAILS.md**, the same paragraph. Old:

> `Lies` and `Few` have no theorem in the models.

New:

> `Lies` and `Few` hold in every model of RCA₀, for both maps over linear orders, and are derivable: each finite list of names lies in a closed tuple whose datum determines what its closed parts look like, in all worlds and for all β, and for each n one number lists the data of all closed tuples with n members (`Lsn.lies_mul`, `lies_add`, `few_mul`, `few_add`) [Lean, no second reader, `lanes/main/agents-2026-12-23/list-names/NOTE.md`].

**ROADMAP-DETAILS.md**, the same paragraph. Old:

> `partsB_true`); the finite lists of the two restriction theorems are not compared [Lean, second reader `audit-combined-19`, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]. These worlds are the ones with a countable κ, and β has the same value in both.

New:

> `partsB_true`) [Lean, second reader `audit-combined-19`, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]. These worlds are the ones with a countable κ, and β has the same value in both. The finite lists of the restriction theorems of the models come from the one of `closed_parts`: for each of its pairs take the type of the chosen places of a least copy. So `ResM` and `ResB` for m ≥ 1, and `RebB`, hold on ℕ as consequences of `closed_parts`, for β + ξ with one list for all well-orders in which the ordinal β has a name (`Lsn.resM_nat`, `resB_nat`, `rebB_nat`, `rebB_lists`) [Lean, no second reader, `lanes/main/agents-2026-12-23/list-names/NOTE.md`].

**lanes/main/weak-base/EXPOSITION.md**, section on one named map. Old:

> | Over linear orders: two closed tuples, also in two worlds, have the same table iff there is an isomorphism between them; an increasing tuple is closed iff its table belongs to one class of tables, the same for all worlds | RCA₀ | `Omr.isoM_iff`, `Omr.isoB_iff`, `Omr.rep_mul`, `Omr.rep_add` | yes, `Omr.isoM_prv`, `Omr.isoB_prv`, `Omr.repM_prv`, `Omr.repB_prv` | `audit-combined-19` |

New:

> | Over linear orders: two closed tuples, also in two worlds, have the same table iff there is an isomorphism between them; an increasing tuple is closed iff its table belongs to one class of tables, the same for all worlds | RCA₀ | `Omr.isoM_iff`, `Omr.isoB_iff`, `Omr.rep_mul`, `Omr.rep_add` | yes, `Omr.isoM_prv`, `Omr.isoB_prv`, `Omr.repM_prv`, `Omr.repB_prv` | `audit-combined-19` |
> | For β + ξ this class is a set of the model, the same for all β | RCA₀ | `Lsn.rep_all`† | yes, `Lsn.repS_prv`† | nobody yet |
> | Over linear orders: for each n one finite list contains the tables of all closed n-tuples, for all worlds and all β | RCA₀ | `Lsn.few_mul`†, `Lsn.few_add`† | yes, `Lsn.fewM_prv`†, `Lsn.fewB_prv`† | nobody yet |
> | Over linear orders: each finite list of names lies in a closed tuple, and two closed tuples with the same table have closed parts with the same tables at the same places, also in two worlds | RCA₀ | `Lsn.lies_mul`†, `Lsn.lies_add`† | yes, `Lsn.liesM_prv`†, `Lsn.liesB_prv`† | nobody yet |

**lanes/main/weak-base/EXPOSITION.md**, "The restriction theorem". Old:

> For β + ξ the list may depend on the well-order and on β. In general it cannot be the same for all well-orders, even for one β and one point [`Ref.no_common`; read by `audit-combined-17`].

New:

> For β + ξ the list may depend on the well-order and on β. In general it cannot be the same for all well-orders, even for one name β and one point [`Ref.no_common`; read by `audit-combined-17`]; in the example the name stands for two different ordinals. For the usual numbers one list serves for all well-orders in which β names the same ordinal, and the three theorems follow there from the one on ordinals [`Lsn.rebB_lists`†, `Lsn.rebB_nat`†, `Lsn.resM_nat`†, `Lsn.resB_nat`†].

**lanes/main/agents-2026-12-23/named-strength/NOTE.md**, row 3. Old:

> | 3 | copies = finite closed sets; one pattern iff isomorphic; `Lies`, `Few` (X linear) | RCA₀ | RCA₀ [the first two: Lean, `../omega-rest/NOTE.md`] | RCA₀ [the first two: Lean, `../omega-rest/NOTE.md`] | RCA₀ |

New:

> | 3 | copies = finite closed sets; one pattern iff isomorphic; `Lies`, `Few` (X linear) | RCA₀ | RCA₀ [Lean, `../omega-rest/NOTE.md`, `../list-names/NOTE.md`] | RCA₀ [Lean, `../omega-rest/NOTE.md`, `../list-names/NOTE.md`] | RCA₀ |

**lanes/main/agents-2026-12-23/restriction-models/NOTE.md**, point 5. Old:

> The finite lists are still not compared: `../omega-rest/NOTE.md`.)

New:

> The finite lists: `ResB` and `ResM` on ℕ, for m ≥ 1, now follow from `closed_parts`, `Lsn.resB_nat`, `Lsn.resM_nat`, `../list-names/NOTE.md`.)

**lanes/main/agents-2026-12-23/restriction-beta/NOTE.md**, point 6. Old:

> the finite lists are not compared: `../omega-rest/NOTE.md`.)

New:

> `RebB` on ℕ now follows from `closed_parts`, `Lsn.rebB_nat`, `../list-names/NOTE.md`.)

**lanes/main/agents-2026-12-23/omega-rest/NOTE.md**, end of point 5. Old:

> They stay [hand] there.

New:

> They stay [hand] there. (Added 24 December: points 1, 3 and 5 are done in `../list-names/NOTE.md`.)
