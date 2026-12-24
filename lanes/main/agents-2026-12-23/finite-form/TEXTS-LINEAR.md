# finite-linear: suggested texts

For the main thread. Each old text was counted: exactly 1.

## lanes/main/weak-base/EXPOSITION.md

1. The new part is `SECTION.md` in this folder. Put it as it is before the line `## 3. Closed sets of points of one measure`.

2. Old:

> at present there is none.

New:

> at present these are only in the part “A finite form of covering” of section 2.

3. Old:

> except the names of the last part of section 2, on PAT (statements and axioms in `gentzen-page/scratch/PageG.lean`),

New:

> except the names of the last two parts of section 2, on PAT (statements and axioms in `gentzen-page/scratch/PageG.lean`) and on the finite form of covering (in `finite-form/scratch/PageF.lean`),

4. Old:

> From the forms below ε₀ it goes on to a system of arithmetic: see the last part of section 2.

New:

> From the forms below ε₀ it goes on to a system of arithmetic: see “From the well-order to a system of arithmetic” in section 2.

## ROADMAP.md

Old:

> the bound k + i in place of 2^(k^(i+1)) is there by hand; no bound for n) (component 5);

New:

> the same with at most k + i rows for the i-th tape: `flmArSent_nat`, `flmAr_patAr_prv`, `flmAr_paAr_prv` [Lean, no second reader yet; the proof by hand was read by N:reader-1]; the form with 2^(k^(i+1)) implies it, `ffmAr_flmAr_prv`; no bound for n) (component 5);

## ROADMAP-DETAILS.md

Old:

> without the bound on the rows it is false in every model of RCA₀ (`unbounded_not`). Modules `RoadWeakBaseFnf*`, `lanes/main/agents-2026-12-23/finite-form/NOTE.md`, second reader N:reader-1.

New:

> without the bound on the rows it is false in every model of RCA₀ (`unbounded_not`). Modules `RoadWeakBaseFnf*`, `lanes/main/agents-2026-12-23/finite-form/NOTE.md`, second reader N:reader-1. *With at most k + i rows for the i-th tape* (`Flm`, sentence `flmArSent` without set variables: `ar_flm`, `tru_flmArSent`) the same holds: true on ℕ, by compactness and without a bound for n (`flmArSent_nat`; for the tapes of the library `flm_tapes`), and RCA₀ derives that it implies `patArSent` and `paArSent` (`flmAr_patAr_prv`, `flmAr_paAr_prv`). In every model of RCA₀ a descent of notations with at most 2^(k^(i+1)) letters gives one with at most K + t letters (`slow`). The form with 2^(k^(i+1)) implies the one with k + i (`ffmAr_flmAr_prv`); the converse is not claimed. Modules `RoadWeakBaseFnl*`, NOTE section 5, no second reader yet.

