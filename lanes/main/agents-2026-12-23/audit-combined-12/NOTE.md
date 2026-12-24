# audit-combined-12: second reader for `RoadWeakBaseReb*`

24 December 2026, Claude (Opus 5.6), subagent. Read: all of `RoadWeakBaseReb{Typ,Num,Up,Low,Sen}` (commit `1df5689`) with the proofs, `closed_parts`, and the note `restriction-beta`.

**No error.** `RebB` is the restriction theorem for ξ ↦ β + ξ with one difference in strength, the range of the list T, which the texts state. Nothing had to be sent to agent C.

## Missing or to know

1. **On paper one list serves all worlds for a given ordinal β; in `RebB` each world has its own.** What this costs [hand, my own argument]:
   - *Same β, longer world: nothing.* If D′ is an initial segment of D that contains the exponents of β, then the list for D serves D′. Closed sets, data and types of tuples over D′ are the same in D, since hulls and stops do not go above the points, and whatever is below a tuple over D′ at each place is over D′. So on ℕ, where two well-orders are always comparable, `RebB` gives the form of `closed_parts`: finite types are countably many, so one long enough world is enough.
   - *Same form of β, other gaps: one list does not exist.* Here the form of β is its number of terms and which of them are equal. Take β = ω^b, m = 1 and Θ = {type of β, type of a point ω^(a₄) + … + ω^(a₀) with a₀ < … < a₄ < b}. With two exponents below b, β is the only and so the minimal point; with seven, the other point is below β and β is not minimal. So T must contain the type of β in the first world and not in the second.
   - *If only "each tuple is above a least tuple of a type in T" is asked,* one finite list for all worlds and all β of one form should exist: keep canonical tuples, ordered place by place and by the number of exponents used in each gap. Not written out.
2. Worlds are ω^X that contain β, points are below ω^X. In `closed_parts` a world is any ordinal, also one below β or no power of ω. Said nowhere in the note.
3. m = 0 is allowed in `RebB`; `closed_parts` assumes 0 < m. Harmless.
4. That `RebB` on ℕ is `closed_parts` for β + ξ is not a theorem (item 6 of the note). The hand sections of the note: for a fixed m ≥ 2 I followed both lower bounds and found no gap; the sketch for m = 1 I did not check. Same model as the author.

## The definitions

| Item | Verdict |
|---|---|
| `HullB` | closed, contains the points, and its members lie in each closed set that contains the points: right |
| `TypB` | the datum of the hull with the places of the points; exists and is unique for each tuple (`typB_ex`, `typB_uniq`) |
| `MinB` | "below at all places implies equal"; the same as "no tuple of the property is below and strictly below at one place" [Lean, `minB_strict`] |
| `LeaT` | has the type t and is below each tuple of type t at all places: right |
| `RebAt` | elements of T are in Θ; minimal iff least tuple of a type in T; each tuple of the property is above one of these. These are the three clauses of `closed_parts` |
| `RebB` | order of the quantifiers: well-order, β, m, Θ, then T. So T may depend on all four |
| `InvB`, `propB_iff`, `typInB_inv` | the hypothesis `inv` of `closed_parts` within one world; right. With them `RebB` gives the theorem in the words of `closed_parts`, for each such Φ whose set of types is a set of the model [Lean, `reb_words`] |
| β = 0 | `HullB`, `LeaT`, `MinB` become `Hull`, `Lea`, `MinP` by definition [Lean] |
| `rebX` | indices read one by one: X1, X0 are D, L, then under the third set quantifier X2, X1 and X0 = Θ; right. `tru_reb` proves it anyway |
| `reb_prv` | one sentence, `rebSent ⟺ (collSent ⋏ owqSent)`, by completeness; right |

**Is the dependence said clearly enough?** Yes in the module text, at `RebB`, on the page and in ROADMAP-DETAILS. Not in the header of `RebSen` and not in the row of ROADMAP.md; text below.

## The proof

- `reb_up` compares canonical tuples only. Three points I checked with care: `typB_ren` needs a closed superset that uses only exponents of the points (`own_sup`), and β itself is respected by `rB`; `cano_low` takes at each number the smaller exponent, and `Mn.lt'` uses that the numbers in a gap have no holes (`Num.ini`); the least tuples of the kept types come from one use of BΣ⁰₂, on a Π⁰₁ condition.
- `lea_of_reb`: the points are all members of y, so the least tuple is the least copy. The well-order and β are those of y, so no uniformity is used.
- `woq_of_reb`: only β = 0 and the world ω, all m.

## Checks

`scratch/Ctl.lean`: `reb_words`, `minB_strict`, three examples, axioms of 12 theorems of `Reb*`: exit 0, only propext, Classical.choice, Quot.sound.

## Suggested texts

`lanes/main/weak-base/EXPOSITION.md`: daggers of `Reb.reb_iff` and `Syn.reb_prv` removed by me.

**ROADMAP-DETAILS.md**, old (once):
> [Lean, `RoadWeakBaseReb*`, not audited, `lanes/main/agents-2026-12-23/restriction-beta/NOTE.md`]

new:
> [Lean, `RoadWeakBaseReb*`, second reader `lanes/main/agents-2026-12-23/audit-combined-12/NOTE.md`, `lanes/main/agents-2026-12-23/restriction-beta/NOTE.md`]

**ROADMAP.md**, old (once):
> (`reb_prv`) [Lean, not audited, N:restriction-beta]

new:
> (`reb_prv`), with a list that may depend on the well-order and on β [Lean, second reader N:audit-combined-12, N:restriction-beta]
