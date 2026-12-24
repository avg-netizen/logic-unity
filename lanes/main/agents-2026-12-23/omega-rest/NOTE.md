# omega-rest: what was left for the maps ω·ξ and β + ξ

24 December 2026, Claude (Opus 5.6), subagent. Task: the statements that `../omega-column/NOTE.md` left open. Six modules `lean/LogicUnity/CrossRepo/RoadWeakBaseOmr{Aca,Iso,Std,Sys,Rep,Sen}.lean`, namespace `WeakBase.Omr`. Nobody but the author has read them.

**Answer.**

* (a) "Over every well-order ω + Y one function gives the least copies of all closed tuples" is ACA₀, in every model of RCA₀ and as a derivable sentence. More exactly, for one infinite linear order Y: such a function exists iff one function gives the first m elements of Y for all m.
* (b) On ℕ the notions of the models are the notions of `rep S`: closed, copy, the hypothesis of `rep_recover`, types of points, and the hypothesis of `closed_parts`; for ω·ξ and for β + ξ.
* (c) Representation and isomorphism are theorems in every model of RCA₀, for both maps, and derivable sentences.

## 1. Weak points and what is missing

1. **The finite list of `closed_parts` is not compared.** `partsM_true` and `partsB_true` say that the properties Φ and their minimal lists of points are the same on both sides, and `leaM_true`, `leaT_true` say the same for "least of its type". But `closed_parts` gives a finite set of pairs (P, places) and `ResM`, `ResB`, `RebAt` a number that lists types. No theorem says that one of the statements follows from the other.
2. **The comparison covers the worlds that have names**: ω^(ω + κ) for ω·ξ and ω^κ for β + ξ, κ the order type of a well-order on a set of numbers, and β < ω^κ. `rep S` has all ordinals as worlds. `RebB` also allows a list for each well-order and each β, while `closed_parts` has one list for all worlds.
3. **For β + ξ the patterns are not shown to form a set of the model.** `rep_add` says "the datum of a closed tuple over the numbers, for some β₀". For ω·ξ it is one set (`rep_mul`).
4. In a model an isomorphism is a code h of a map of places. By `iso_idn` it is the identity, so the statement says: the same length, and the same relations place by place. This is also the content of `IsoS` for finite sets.
5. `Lies` and `Few`, which stand in the same row as representation in `../named-strength/NOTE.md`, have no theorem in the models. They stay [hand] there. (Added 24 December: points 1, 3 and 5 are done in `../list-names/NOTE.md`.)
6. `LeaFM` starts from a closed tuple, not from a datum. The form for data is not stated.
7. The statements on types of points ask for m ≥ 1 points.
8. The derivations in RCA₀ exist by the completeness theorem. They are not written down.

## 2. Argument

**(a) Upper side.** The datum P of y is computed from y. `can_fn` gives from P the canonical tuple and the number r of elements of Y in it. The least copy is the image of the canonical tuple under the first r elements of Y (`img_least`). So one function for the first elements gives one for the least copies. ACA₀ gives the first elements of an infinite well-order. If Y has no m-tuple for some m, take a longest least tuple; its beginnings are the least tuples.

**(a) Lower side.** For x₀ < … < x_(m−1) in Y the tuple 0, ω^(1, x₀), …, ω^(1, x_(m−1)) is closed: ω·ξ does not move names without a finite exponent. All these tuples are copies of each other. In the least copy the exponents are again in Y, since tuples with the same datum have the same finite exponents (`same_dat`). So they are the first m elements. Then `ca_of_first`.

**(b)** φ⁺(0, n) = n and φ⁺(1, u) = ω + φ(u) is the rank function of ω + Y, so everything in `RoadWeakBaseNamStd` applies to it with β = 0. That the relation "x = ω·z" of names is the one of the values comes from `mul_map` and `mul_true`. With this `ClosedM` is `ClS`. For two tuples of the same length `IsoS` can be read place by place, because there is only one order isomorphism between finite orders (`iso_core`); isomorphic sets have the same number of elements (`iso_len`).

*Recovery.* Let g name f. If f carries copies to copies, a closed tuple y goes to an increasing tuple with isomorphic values, so with the same datum. Conversely the points of a copy c of P have names y, closed; g gives a tuple with the same datum, so f ∘ c is isomorphic to c, and an increasing tuple with a closed isomorphic set is a copy of the same P (`copy_of_iso`). If g keeps all patterns, it takes names to names, since every name is in a closed tuple; so it names some f (`keep_fun`).

*Types.* The least closed tuple around s has as values the least closed superset, also among infinite closed sets, since the intersection with a finite closed set is a finite closed set and has names. A common datum gives a common pattern place by place (`pat_ex`). So the number t = (datum, places) agrees iff (P, σ) agrees.

**(c) Isomorphism.** From a common datum the identity is an isomorphism. From an isomorphism: it is the identity on places; 0 is at the place 0 in both; "is a value of S" holds iff there is a member with S z = y, since both are closed. So all facts agree.

**(c) Representation.** For ω·ξ, O is the set of `can_fn`. For β + ξ: list the exponents of y and of β in increasing order and replace each by its number. This keeps the datum and gives a tuple over the numbers; it is closed by `two_closedB`. The other direction is `two_closedB` again.

## 3. Definitions

| Name | Place | Meaning |
|---|---|---|
| `LeaFM` | `Aca` 27 | some function of the model takes each closed tuple over ω + Y to its least copy; one order Y |
| `IsoP`, `IsoR` | `Iso` 27, 33 | h codes an order isomorphism from the places of y to those of c; h keeps "x′ − x ≤ y′ − y" and "y = x + ω^e" |
| `IsoB`, `IsoM` | `Iso` 38, 41 | and the map: S x = y iff S (h x) = h y; for β and β′ in two worlds; for ω·ξ |
| `Sam` | `Iso` 67 | the five kinds of facts of `DatB` hold at the same places of y and c, in two worlds |
| `PatB` | `Iso` 207 | P is the datum of a closed tuple over the numbers in their usual order, for some β₀ |
| `rks` | `Std` 26 | on ℕ: the rank function of ω + Y; (0, n) has rank n, (1, u) has rank ω + φ(u) |
| `Sys` | `Sys` 31 | what the comparison with `rep S` uses about a family of countable worlds; proved for both maps (`sysM`, `sysB β`) |
| `InvS` | `Sys` 408 | the hypothesis `inv` of `closed_parts` on Φ, word for word, in the lowest universe |

## 4. Theorems

In every model of RCA₀:

| Theorem | Place | Content |
|---|---|---|
| `leaFM_of` | `Aca` 34 | Y linear: a function that gives the first r elements whenever Y has r elements gives `LeaFM` |
| `leaFM_iff_fst` | `Aca` 143 | **Y linear and infinite: `LeaFM` iff one function gives the first m elements of Y for all m** |
| `leaFM_fin` | `Aca` 148 | Y a well-order without increasing m-tuple for some m: `LeaFM` holds |
| `leaFM_iff` | `Aca` 172 | **`LeaFM` for all well-orders Y ⇔ ACA₀** |
| `iso_idn` | `Iso` 45 | an order isomorphism of places is the identity, and the lengths agree |
| `isoB_iff`, `isoM_iff` | `Iso` 120, 146 | **two closed tuples in two worlds have a common datum iff there is an isomorphism**; orders linear |
| `two_closedB` | `Iso` 180 | β + ξ: an increasing tuple with the datum of a closed tuple is closed, also in another world (proof by the reader of `audit-combined-15`) |
| `rep_mul` | `Iso` 196 | **one set O for all linear Y: an increasing tuple of names is closed iff its datum is in O**; O is the set of data that occur over ω + ω |
| `rep_add` | `Iso` 210 | β + ξ: an increasing tuple is closed iff its datum is a pattern (`PatB`) |

On ℕ; Y a well-order on a set of numbers with rank function φ and order type κ:

| Theorem | Place | Content |
|---|---|---|
| `sum_rk` | `Std` 33 | the order type of ω + Y is ω + κ |
| `sh_true` | `Std` 60 | x = ω·z for names iff for their values |
| `closedM_true` | `Std` 73 | **`ClosedM` is `ClS (ω · ·)`** for the set of values |
| `isoB_true`, `isoM_true` | `Std` 145, 167 | **a common datum of closed tuples, in two worlds, is `IsoS`** |
| `copM_true` | `Std` 190 | **`CopM` is `IsoS (ω · ·)`**, so by `rep_iso` "copies of one pattern" |
| `keepM_true`, `keepB_true` | `Rep` 86, 102 | **`KeepM`, `KeepB` for g are `Carries` for the function f of the ordinals that g names** |
| `keepM_emb`, `keepB_emb` | `Rep` 92, 108 | **g keeps all patterns iff it names an embedding of `rep S`** (with `rep_recover`) |
| `typM_true`, `typB_true` | `Rep` 117, 123 | the same type (`TypM`, `TypB`) iff a common type (P, σ) in the sense of `HasType` |
| `leaM_true`, `leaT_true` | `Rep` 70, 76 | "least list of the type t" iff the points are the places σ of the least copy of P |
| `partsM_true`, `partsB_true` | `Rep` 132, 142 | **the properties Φ of `closed_parts` are, on these worlds, the sets Θ of types; "minimal" is the same** |

| Derivable in RCA₀ | Line | Content |
|---|---|---|
| `leaFM_prv` | `Sen` 119 | ACA₀ ⇔ one function to all least copies over every well-order ω + Y |
| `fstM_prv` | `Sen` 121 | the form for one infinite linear order Y |
| `isoM_prv`, `isoB_prv` | `Sen` 123, 125 | isomorphism, for ω·ξ and for β + ξ |
| `repM_prv`, `repB_prv` | `Sen` 127, 129 | representation, for ω·ξ and for β + ξ |

The sentences are in `Sen`; for each there is a theorem `tru_…` that says what it means in a model.

## 5. Checks

* Official build of the six modules: completed, 4175 jobs, no warnings in them (`scratch/build.log`, not committed).
* Axioms: `propext`, `Classical.choice`, `Quot.sound` for all 293 declarations (`scratch/Ax.lean`, `Ax.log`). No `sorry`, no `native_decide`.
* Kernel replay with leanchecker: six modules, all accepted (`scratch/kernel.log`).
* A second reader has to look at `LeaFM`, `IsoP`, `IsoR`, `IsoB`, `IsoM`, `PatB`, `Sys.InvS`, and at the statements in `Rep`. `Sys` is only a tool: the two instances `sysM` and `sysB` prove its fields.

## 6. Next target, suggested

"`ResM` and `RebB` on ℕ follow from `closed_parts`" (point 1): choose for each pair (P, σ) of the list the type t of the places σ of a copy, if it has one, and use `leaM_true`, `leaT_true` and `Shift.least`. Another one is the question of point 3: a bound for β₀ from P would make the patterns for β + ξ a set of the model.

## 7. Suggested text

**ROADMAP.md**, row `rep S`. Old:

> `occM_prv`, `recM_prv`) [Lean, second reader audit-combined-15, N:omega-column]

New:

> `occM_prv`, `recM_prv`) [Lean, second reader audit-combined-15, N:omega-column]; so are representation and isomorphism, for β + ξ, too (`Omr.repM_prv`, `isoM_prv`, `repB_prv`, `isoB_prv`), and that one function to all least copies is equivalent to ACA₀ (`Omr.leaFM_prv`) [Lean, no second reader, N:omega-rest]

**ROADMAP-DETAILS.md**, "Strength of the level with one named map". Old:

> Representation and isomorphism have no theorem of their own in the models.

New:

> Representation: for ω·ξ there is one set of data, the same for all linear orders Y, such that an increasing tuple of names is closed iff its datum is in this set (`Omr.rep_mul`); for β + ξ the datum has to be the datum of a closed tuple over the numbers, for some β₀, and no set is claimed (`Omr.rep_add`). Isomorphism: two closed tuples, in any two worlds, have the same datum iff there is an isomorphism (`Omr.isoM_iff`, `Omr.isoB_iff`). All four are derivable sentences [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]; `Lies` and `Few` have no theorem in the models.

**ROADMAP-DETAILS.md**, the same paragraph. Old:

> that one function to all least copies is equivalent to ACA₀ is [hand] for ω·ξ.

New:

> one function to all least copies for ω·ξ is equivalent to ACA₀, too (`Omr.leaFM_iff`, `leaFM_prv`); for one infinite linear order Y it exists iff one function gives the first m elements of Y for all m (`Omr.leaFM_iff_fst`) [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`].

**ROADMAP-DETAILS.md**, the same paragraph. Old:

> on ℕ closed tuples and copies are those of `rep S` (`closedB_true`, `copB_true`).

New:

> on ℕ closed tuples and copies are those of `rep S` (`closedB_true`, `copB_true`; for ω·ξ `Omr.closedM_true`, `Omr.copM_true`). Also on ℕ, for both maps, on the worlds with names: a function on names keeps all patterns iff it names an embedding of `rep S` (`Omr.keepM_emb`, `keepB_emb`), and the properties in the hypothesis of `closed_parts` are the sets of types, with the same minimal lists (`Omr.partsM_true`, `partsB_true`); the finite lists of the two restriction theorems are not compared [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`].

**lanes/main/weak-base/EXPOSITION.md**, section 4. Old:

> That this agrees with the definition by moving maps is proved for the usual numbers only [`Std.closedB_true`, `Std.copB_true`].

New:

> That this agrees with the definition by moving maps is proved for the usual numbers only [for β + ξ `Std.closedB_true`, `Std.copB_true`; for ω·ξ `Omr.closedM_true`†, `Omr.copM_true`†; for functions on names `Omr.keepM_emb`†, `Omr.keepB_emb`†].

**lanes/main/weak-base/EXPOSITION.md**, section 4, two rows after this one. Old:

> | For ω·ξ over every well-order ω + Y: each nonempty set of copies of a closed tuple has a minimal element | equivalent to IΣ⁰₂ | `Omc.minM_iff` | yes, `Omc.minM_prv` | `audit-combined-15` |

New:

> | For ω·ξ over every well-order ω + Y: each nonempty set of copies of a closed tuple has a minimal element | equivalent to IΣ⁰₂ | `Omc.minM_iff` | yes, `Omc.minM_prv` | `audit-combined-15` |
> | For ω·ξ over every well-order ω + Y: one function gives the least copies of all closed tuples | equivalent to ACA₀ | `Omr.leaFM_iff`† | yes, `Omr.leaFM_prv`† | nobody yet |
> | Two closed tuples in two worlds have the same abstract table iff there is an isomorphism between them; an increasing tuple is closed iff its table is one of a fixed class; for ω·ξ and for β + ξ, linear orders | RCA₀ | `Omr.isoM_iff`†, `Omr.isoB_iff`†, `Omr.rep_mul`†, `Omr.rep_add`† | yes, `Omr.isoM_prv`†, `Omr.isoB_prv`†, `Omr.repM_prv`†, `Omr.repB_prv`† | nobody yet |

**lanes/main/weak-base/EXPOSITION.md**, section 4. Old:

> That one function to all least copies needs ACA₀ also for ω·ξ is argued by hand only *(`named-strength`)*.

New:

> One function to all least copies needs ACA₀ also for ω·ξ: it shows the first m elements of Y for all m [`Omr.first_of_leaFM`†].

**lanes/main/agents-2026-12-23/named-strength/NOTE.md**, row 3. Old:

> | 3 | copies = finite closed sets; one pattern iff isomorphic; `Lies`, `Few` (X linear) | RCA₀ | RCA₀ | RCA₀ | RCA₀ |

New:

> | 3 | copies = finite closed sets; one pattern iff isomorphic; `Lies`, `Few` (X linear) | RCA₀ | RCA₀ [the first two: Lean, `../omega-rest/NOTE.md`] | RCA₀ [the first two: Lean, `../omega-rest/NOTE.md`] | RCA₀ |

**lanes/main/agents-2026-12-23/named-strength/NOTE.md**, row 7. Old:

> | 7 | one function to all least copies | ⇔ ACA₀ | ⇔ ACA₀ | ⇔ ACA₀ | ⇔ ACA₀ |

New:

> | 7 | one function to all least copies | ⇔ ACA₀ | ⇔ ACA₀ [Lean, `../omega-rest/NOTE.md`] | ⇔ ACA₀ [Lean, `../hand-remarks/NOTE.md`] | ⇔ ACA₀ |

**lanes/main/agents-2026-12-23/restriction-models/NOTE.md**, point 5. Old:

> the data `DatM` have no such theorem.

New:

> the data `DatM` have no such theorem. (Added 24 December: they have one now, `Omr.isoM_true`; and the properties in the hypothesis of `closed_parts` are the sets of types, `Omr.partsM_true`, for β = 0 `Omr.partsB_true`. The finite lists are still not compared: `../omega-rest/NOTE.md`.)

**lanes/main/agents-2026-12-23/restriction-beta/NOTE.md**, point 6. Old:

> 6. That `RebB` on ℕ is `closed_parts` for β + ξ is not a theorem.

New:

> 6. That `RebB` on ℕ is `closed_parts` for β + ξ is not a theorem. (Added 24 December: the properties, the types, "minimal" and "least of its type" agree, `Omr.partsB_true`, `Omr.typB_true`, `Omr.leaT_true`; the finite lists are not compared: `../omega-rest/NOTE.md`.)
