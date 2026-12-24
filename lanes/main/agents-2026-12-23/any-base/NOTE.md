# any-base: the finite theorem for every base step

24 December 2026, Claude (Opus 5.6), subagent. Paper proof: `PROOF.md`. Lean: `RoadWeakBaseBas{Row,Read,Ord}` (628 lines), namespace `WeakBase.Bas`, every model of RCA₀.

## Missing or weaker than one might expect

1. **No parser over T in Lean.** There a canonical tape over T is a tape that is printed from some legal source (`Tp`). This is a class given by ∃; that it is a set of the model is shown on paper only, through the parser. So Lean says "linear order, and with KT(Σ) no sequence of the model descends", not `WO D L`. For the base ε both agree (`tp_eps`).
2. **One condition more in Lean than on paper:** no row of T(j) has the form (0,·,·,3,…). On paper it is removed by an extra argument (section 4), which has no second reader and is not in Lean.
3. The link from the library's `Segment T` to the structure `Stp` in ℕ is by hand. No sentences for `Prv` were made.
4. That the families of the library have the properties was read from their definitions, not proved in Lean. The table in section 7 of `PROOF.md` also names those that I did not look up.
5. Whether the condition "the first row begins with 3" is needed is open: the three steps in the test that violate it still had unique reading.

## Answers

**a. Which properties are used?** For "KT(Σ) implies well-order; without it linear" *none*: it needs only that the parser returns legal sources and that print depends only on the canonical source [Lean, `order_any`]. The step matters for the other half, that every legal source has its tape among the codes, and that the order of tapes is the order of values. There two properties are used: |T(j)| ≥ 1 is constant, and the first row begins with 3. Both follow from `Segment T`; the part of `Jumps T F` on ranks is not used.

**Is there a way without repeating the parser?** Yes, in this sense: the order of values does not see T, so the tapes over T are the image of the canonical codes over ε under "read, then print over T", a function of the model which keeps the order in both directions [Lean, `carry`, `change`]. What has to be shown for T is only that printing is injective on canonical sources, that is unique reading over T. I found no map of rows that gives this from ε. But U.4, U.5 and U.7 are already stated in Lean without the step, so only the lemmas in which T₀ occurs had to be done again: about 350 of the 3,000 lines, made by a script from the old files (`scratch/gen.py`, `asm.py`).

**b. In models.** `Stp`: a function T of the model with these properties; `Stp.of B`: the step given by one tape B at the place 5, B any number of the model of the right form.

| | |
|---|---|
| `unique_reading` | p, q legal, R_k(p) = R_l(q) over T ⇒ p⟨k⟩ = q⟨l⟩ |
| `prt_iff`, `tLt_prt` | same tape iff ≡ values; order of the tapes = order of the values |
| **`tp_lin`**, **`tp_wo`** | linear; with KT(Σ) no sequence of tapes descends |
| **`change`**, `carry` | the order is the same over all steps; the function from ε to T |
| `prt_eps`, `tp_eps` | over ε: the old print, the old codes, the old order |
| `order_any` | the part without any condition |
| `Stp.add`, `.cap`, `.feed`, `.up`, `Tb_up` | more steps; T_{k+n} over T is T_n over T_k |

*Estimate for the rest:* the parser over T with its completeness would be again 300 to 400 lines of the same kind and would give `WO D L` and sentences. I stopped before it, because it would repeat existing files.

**c. The families.** All that are proved to be `Segment` satisfy the two properties. Full base steps (`Jumps`): `epsStep`, and from T also `upgrade T`, `omegaRows T`, `largeRows T`, `attach A T` for a position A. The third condition holds for them too, by reading. Table: `PROOF.md`, section 7.

## Checks

- Official build: 5,879 jobs, exit 0. Kernel replay of the three modules: exit 0. The main theorems use only propext, Classical.choice, Quot.sound.
- `scratch/anyb.py` [computation]: the tests of unique reading (13,535 sources at two levels, tapes up to 900 rows; all readings listed for tapes up to 125 rows) for twelve steps T(5): ε, `feedTwo`, the row (3,4,5,6;1) alone, `upgrade ε`, `largeRows ε`, four steps with rows (0,1,2,3,…) (bad0 to bad3), three with a first row (0,…) (no2, no2b, no2c). Output: `scratch/results.txt`. There the family "ups" stopped with an error of the script; it was run again as "large". Always: equal tapes have equal values, and each listed tape has exactly one reading. The four steps bad0 to bad3 violate the third condition; so they test section 4 of the proof.
- Page `lanes/main/weak-base/EXPOSITION.md`: one new row, with †; all names on the page checked again (49 and 63 names, exit 0).

A second reader should look at section 4 of `PROOF.md` (B.1 to B.3, above all the induction on N) and at `Stp`, `Tp`, `tLt`.

## Suggested texts

**ROADMAP.md**, old (once):
> with instructions [hand, not read by anyone yet, N:finite-paper].

new:
> with instructions [hand, not read by anyone yet, N:finite-paper]. The same holds over every base step whose first row begins with 3 and whose number of rows is constant and not 0: the order of the tapes is the order of the values and does not depend on the step [hand; Lean in every model of RCA₀ with one more condition on the step, `Bas.tp_wo`, `Bas.change`; no second reader, N:any-base].

**ROADMAP-DETAILS.md**, old (once):
> **Toward a proof in Lean** (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`):

new:
> **For every base step, 24 December** (`lanes/main/agents-2026-12-23/any-base/PROOF.md`, `NOTE.md`): let T(j) be any rows whose number is ≥ 1 and the same for all places j, with a first row (3,…); every `Segment T` of the library is of this kind. Then each legal source has a canonical tape over T, two sources have the same tape iff their values are equivalent, the tapes are linearly ordered by the values, with KT(Σ) they are a well-order, and the orders over any two such T are isomorphic [hand, no second reader]. In Lean, in every model of RCA₀, for steps that also have no row (0,·,·,3,…): `Bas.unique_reading`, `Bas.prt_iff`, `Bas.tp_lin`, `Bas.tp_wo` (no sequence of the model descends), `Bas.change`, `Bas.carry` [Lean, `RoadWeakBaseBas*`, no second reader]. Not in Lean: the parser over T, so the canonical tapes over T are a class there and not a set of the model.
>
> **Toward a proof in Lean** (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`):

**lanes/main/mixed/EXPOSITION.md**, old (once):
> For the simplest base there is also a proof without ranks that the standard forms have no infinite descending sequence, from a form of Kruskal's theorem for finite trees: on paper over the weak theory RCA₀, and in Lean in every model of RCA₀ (section 5).

new:
> There is also a proof without ranks that the standard forms have no infinite descending sequence, from a form of Kruskal's theorem for finite trees: on paper over the weak theory RCA₀, and in Lean in every model of RCA₀; first for the simplest base (section 5), then for every base *(the general case by hand; in Lean, `WeakBase.Bas.tp_wo`†, with one more condition on the base; `lanes/main/agents-2026-12-23/any-base/NOTE.md`)*.
