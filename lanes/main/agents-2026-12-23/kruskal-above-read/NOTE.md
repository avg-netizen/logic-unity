# kruskal-above-read: second reading of `kruskal-above`

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadWeakBaseKpi{Ax, Thin, Min, Main, Cap, Ffm, Nat}`, the note, and the texts on ROADMAP, DETAILS, the RCA₀ page and `PROVISIONAL-GEMINI.md`. Another session of the same model wrote them.

**Verdict.** No error in Lean, none in the proof by hand. Two places on the RCA₀ page are unclear (section 1).

## 1. Errors and missing things

- **RCA₀ page, "It is true":** "after the first three rows of a tape … in row number n, counted from 0, they are at most n + 5" does not say where the count begins. `sb_RR` counts from 0 *after* the first three rows. Also, `sb_RR` bounds the rows; the bound for the codes that the argument needs is `rcg_cap`, which uses arithmetical comprehension. New text below.
- **RCA₀ page, section 6:** the axioms are given as "the set of all a with ∀X θ(a, X) exists", without saying that θ may contain other numbers and sets as parameters. `PI1` allows them, and the proof uses three set parameters. New text below.
- `KpiMin` says that the only use of comprehension for ∀X θ is `PiCA.one`. Arithmetical comprehension is also taken from this scheme, with a dummy X (`compr`). The note says so; the remark in the module is right for a real set quantifier.
- Not proved, and said so by the lane: whether less is enough; a written derivation; a bound for n; `flm_tapes` without the older modules.

## 2. The system `PI1`

- θ has no set quantifier; its set variable 0 is the X of ∀X, its number variable 0 the a; any number of further number and set variables, all closed by ∀ in front. The new set Y does not occur in θ (`upS` in `compAx`). One quantifier ∀X, no block. Induction is that of RCA₀ (Σ⁰₁).
- **The scheme written again** (`scratch/Check.lean`): `Ar1`, relations between numbers and one set X, built from equations, order, membership in a set of the model, membership in X, not, and, for all numbers; `MyPi`: {a : for all X, P(a, X)} is a set of the model. It uses neither `Arith` nor `compAx`. `same : PiCA 𝔐 ↔ MyPi 𝔐`, for every structure.
- **The usual form:** `textbook`, `textbook'`: a structure is a model of `PI1` iff it satisfies the eight basic axioms, induction for its sets, and `MyPi`. So it is Π¹₁-CA₀ as usually stated, with restricted induction.
- `pi1_iff`, `pi1_nat`, `pi1_aca` say what their texts say.

These theorems are in a scratch file that compiles (`scratch/Check.log`, usual three axioms), not in the library.

## 3. The minimal bad sequence and `kt_pi`

- `badF` says: X is total and unique, its values are in set 1, no i < j with the pair in set 2, and X agrees with the entries listed in set 3. `PiCA.one` takes the complement of ∀X ¬`badF`; right.
- Where comprehension enters, by a script over the seven modules (`scratch/Where.lean`): `PiCA.one` only in `ext_set`, `ext_set` only in `leftmost`; all else through `PiCA.sigma` in `leftmost` and `good_of` ("least", `thin`, `often`). This is (C1) to (C5) of the note. `branch` (step 3) uses only RCA₀.
- Nonstandard P, Q: both are any elements of the model, the bound of the labels is P + Q in the model, and `ktSent` is only the instance used. The recursions go through `rec_ex`, which takes the least next value inside the model; the inductions are those of the model, for formulas with set parameters. No choice for the model and no induction from outside enters; Lean's `Classical` serves case distinctions. Since the theorems hold for every structure, such a gap could not be in Lean, only in the note; I found none there.

## 4. `rcg_cap`, `sb_RR`, the finite forms

- **Test** (`scratch/rows.py`, parser programmed from the paper text in `paper-read`): 6,000 different recognized tapes up to 400 rows, 1,441,957 rows, 1,052 sources on levels 1 to 4: the bound holds everywhere, and in every row of the 6,000 tapes the greatest entry was exactly n + 5 (observed, not proved). 1,188 of the tapes were parsed back, 1,033 of them not canonical. 20,000 tapes with one random change: 400 still accepted, the bound holds for them.
- **The two parsers** (`scratch/dec.py`, `Dec.lean`): the library's `decode` and the parser above give the same answer on 99 tapes, 28 accepted, all within the bound.
- `cov_ffm_aca`, `cov_flm_aca`, `pi1_ffm`, `pi1_flm`: right; `ffm_of_cov` has any function B(i) of the model as bound, and n is a number of the model.

## 5. `RoadWeakBaseKpiNat`

Right: soundness and `pi1_nat`, no hypothesis. My own script finds no module of the Gemini list and none named `Gemini` or `Dot` behind the five theorems or the seven others tried; behind `flmArSent_nat` it finds 45, as the lane says (15 and 30). The changed sentence on the page is right, also that ℕ *with all sets* is the model.

## 6. Root file

`roots.py write` changed only `RoadRootWeakBase`: 20 end modules, 279 of the track, 3,823 in all. Official build: exit 0. New end modules: `RoadWeakBaseKpiNat` and `RoadWeakBaseGtsFml`; the second belongs to `gentzen-sets`, was committed in the meantime, and I did not read it.

## 7. Texts

None rests on a result by Gemini. Each old text occurs exactly once (`scratch/texts.py`).

**ROADMAP.md**

Old: `pi1_kt`, `pi1_cod`, `pi1_cov` [Lean, no second reader yet; N:kruskal-above])

New: `pi1_kt`, `pi1_cod`, `pi1_cov` [Lean; N:kruskal-above, second reader N:kruskal-above-read])

**ROADMAP-DETAILS.md**

Old: These are upper bounds only [Lean, no second reader yet; N:kruskal-above].

New: With the eight basic axioms and induction for sets only in place of RCA₀ the system has the same models (`textbook` in the scratch file of N:kruskal-above-read, not in the library). These are upper bounds only [Lean; N:kruskal-above, second reader N:kruskal-above-read].

**lanes/main/weak-base/EXPOSITION.md**

Old: with the axioms "the set of all a with ∀X θ(a, X) exists" for θ without set quantifiers, derives KT(Σ)

New: with the axioms "the set of all a with ∀X θ(a, X) exists" for θ without set quantifiers, where θ may contain further numbers and sets as parameters, derives KT(Σ)

**lanes/main/weak-base/EXPOSITION.md**

Old: in `RoadWeakBaseKpiMain.lean`; no second reader yet]

New: in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`]

**lanes/main/weak-base/EXPOSITION.md**

Old: and the usual numbers with all sets are a model; no second reader yet. An older proof

New: and the usual numbers with all sets are a model; read by `kruskal-above-read`. An older proof

**lanes/main/weak-base/EXPOSITION.md**

Old: [`cov_flm_aca` in `RoadWeakBaseKpiFfm.lean`; no second reader yet]. There a bound for the codes is needed: after the first three rows of a tape each row has at most six entries, and in row number n, counted from 0, they are at most n + 5 [`sb_RR`].

New: [`cov_flm_aca` in `RoadWeakBaseKpiFfm.lean`; read by `kruskal-above-read`]. There a bound for the codes of the tapes with at most N rows is needed [`rcg_cap`]. It comes from this: leave out the first three rows of a tape and count the others from 0; then each row has at most six entries, and in row number n they are at most n + 5 [`sb_RR`].

**lanes/main/PROVISIONAL-GEMINI.md**

Old: (`ffm_true`, `flm_true` in `RoadWeakBaseKpiNat`; N:kruskal-above, section 6; no second reader yet)

New: (`ffm_true`, `flm_true` in `RoadWeakBaseKpiNat`; N:kruskal-above, section 6; second reader N:kruskal-above-read)
