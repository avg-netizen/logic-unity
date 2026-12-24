# Second reading: small levels that disagree (`disagree-plain`, `disagree-mixed`)

23 December. No module, no page and no note of the two lanes was changed. Scratch: `scratch/Dis.lean` (exit 0), `scratch/corr.py` (each old sentence below occurs exactly once).

## Wrong or too strong
1. **ROADMAP, "Two such levels with the same κ need not be comparable".** "Such" points to the sentence before, on levels in which every element is definable. For those nothing is proved here; `levels_disagree_ae` does not say it, and the same paragraph lists it as open.
2. **"Agreement needs both lengths at least κ⁺"** (ROADMAP, NOTE of `disagree-mixed`), and "the border is exactly κ⁺" (NOTE of `disagree-plain`). `DisagreeMixed` gives one short level that disagrees. It does not say that some disagreement occurs above each d < κ⁺, so a smaller bound for both lengths is not excluded.
3. **Three places in ROADMAP still call uniqueness below κ⁺ open.** If κ has a normal measure V on all subsets, it fails with the same length for both: L_d[V] is itself a small level, and L_d[V'] disagrees with it (`same_length` in the scratch file, from `disagree_with_measure`).
4. **`exists_lim` has a hypothesis that its description and the NOTE leave out**: `LongC ξ (d ξ)`. It is more than ω^d = d: it fails at the least d > ξ with ω^d = d (`long_more`). The main theorems are not affected, because the levels that go in have the property.
5. ROADMAP, "no list in L[U] of κ sets of U decides U": too short to be exact; proposal below.

## Right
- **Plain definitions.** `L V d` is the usual hierarchy with V as predicate, and its elements are real sets; "in both levels" is membership of the same subset of κ in both. No coding is involved.
  - Not degenerate: of a set of the level and its complement (if that is in the level) exactly one is large (`exactly_one`); κ > ω (`above_omega`), so ω ≤ ξ in three statements is implied.
  - Not empty: for each small level the iterates in `WfIterates` exist along every linear order (`iterates_there`). V may contain sets outside the level, but no statement uses them.
- **Hypotheses.** All statements except `AgreeFromPlus` assume a normal measure on all subsets of some κ; this cannot be proved to exist. `AgreeFromPlus` assumes only the two levels. There "y in the second level" is not needed (`agree_one`). In `DisagreeMixed` one short level and one y serve for all V and d' (`mixed_uniform`).
  In `DisagreeOverList` lists exist, for example κ × κ. The assumption of `DisagreePlusMany` holds if all sets are in L[V] [hand]; it is not derived from the measure, and ROADMAP says so.
- **`exists_lim`**, read line by line with `MixLim`, `MixUp`, `MixLev`: no gap in the argument. A choice of one element for each ξ is constant almost everywhere, since the elements are listed below ξ; Łoś's theorem is proved for all formulas; the limit is a level because one formula recognizes levels;
  |d'| ≤ κ since each ordinal of the limit has a name in Ω; for well-foundedness one ξ is found for a whole countable sequence, by countable completeness. The set y at κ is {b : b ∈ y_ξ for almost all ξ}, and it is large in the limit iff y_ξ is large for almost all ξ.
- **EXPOSITION, "Small levels"**: each sentence says what its theorem says. It leaves out that also ω^d = d, which only makes it weaker.
- Axioms of the ten plain theorems, `exists_lim`, `disagree_measure`, `levels_disagree_ae`: propext, Classical.choice, Quot.sound.

## Corrections
1. `ROADMAP.md`
   - old: **Two such levels with the same κ need not be comparable:** if U
   - new: **Two small levels with the same κ need not be comparable** (nothing is said on definable elements here)**:** if U
2. `ROADMAP.md`
   - old: y ∉ U (`disagree_measure`), so agreement needs both lengths at least κ⁺ (`DisagreeMixed`).
   - new: y ∉ U (`disagree_measure`; L_d[U] is a small level too, so κ and d do not determine the measure), so in `AgreeFromPlus` it is not enough that one length is at least κ⁺ (`DisagreeMixed`); whether some bound below κ⁺ would do for both lengths is not examined.
3. `ROADMAP.md`
   - old: no list in L[U] of κ sets of U decides U (`disagree_list`)
   - new: for each list in L[U] of κ sets of U there is a small level at κ that has all of them as large sets and still disagrees with U (`disagree_list`)
4. `ROADMAP.md`
   - old: For δ < κ⁺, so for the structures of `exists_level_card`, uniqueness is open.
   - new: For δ < κ⁺ uniqueness fails for some ample δ, also with well-founded iterates, if κ has a normal measure on all subsets (`disagree_measure`); without this hypothesis, so for the structures of `exists_level_card`, it is open.
5. `ROADMAP.md`
   - old: that κ and δ determine the measure for small δ;
   - new: whether κ and δ determine the measure for small δ when κ has no normal measure on all its subsets (if it has one, they do not for some δ < κ⁺, `disagree_measure`);
6. `ROADMAP.md`
   - old: uniqueness of the measure for one κ when V is normal only at some δ < κ⁺. From κ⁺ on
   - new: for which δ < κ⁺ the measure is unique for one κ, when V is normal only at δ (it is not for all δ, `disagree_measure`). From κ⁺ on
7. `disagree-plain/NOTE.md`
   - old: - So the border for "both lengths large enough" is exactly κ⁺: |d|, |d'| = |κ| is not enough, d, d' ≥ κ⁺ is.
   - new: - So |d|, |d'| = |κ| is not enough, and d, d' ≥ κ⁺ is. Whether, for a given κ, some bound below κ⁺ is enough for both lengths is not examined.
8. `disagree-mixed/NOTE.md`
   - old: So in `AgreeFromPlus` both lengths must be at least κ⁺.
   - new: So in `AgreeFromPlus` it is not enough that one length is at least κ⁺.
9. `disagree-mixed/NOTE.md`
   - old: - `exists_lim`: for almost all ξ let a small level L_{d ξ}[W ξ] at ξ be given.
   - new: - `exists_lim`: for almost all ξ let a small level L_{d ξ}[W ξ] at ξ be given, with the additional condition `LongC` (so d ξ is a limit of ordinals e > ξ with ω^e = e; the levels of `levels_disagree_ae` have it, and the limit has it again).
10. `disagree-mixed/NOTE.md`
   - old: So agreement needs both lengths at least κ⁺ (`DisagreeMixed`).
   - new: So it is not enough for agreement that one length is at least κ⁺ (`DisagreeMixed`).
11. `RoadCrossRootMainCoitMixLev.lean`
   - old: there is given a small level L_{d ξ}[W ξ] at ξ. Then
   - new: there is given a small level L_{d ξ}[W ξ] at ξ with `LongC ξ (d ξ)`, so that d ξ is a limit of ordinals e > ξ with ω^e = e. Then

Out of date, not wrong when written: `PlainDis` ("Not treated: d < κ⁺ ≤ d'") and points 2 and 3 of the NOTE of `disagree-plain`; both are now treated in `PlainMix`.

## Not checked
- The proofs in `CoitDis*` except `DisAe`, and in `MixRel` (statements only). In `MixTwo` the proof of `no_agr_rel` was read, the rest not to the end. They are checked by the kernel.
- That `IsIterate` is the usual iterated ultrapower: taken from the earlier audits of `PlainMeas`.
- The [hand] remarks in both notes (all measures from one pair, λ many, the reason by the ultrapower), and the literature.
