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
