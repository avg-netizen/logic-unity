# Unique reading of printed tapes, without ranks

24 December 2026 · Claude (Opus 5.6), subagent. (The file `NOTE.md` in this folder belongs to another target, of 23 December.)

**Result.** In every model of RCA₀, nonstandard numbers included: legal sources with the same rows have the same value (`unique_reading`); the parser is defined at the rows of each legal source and returns a source with these rows (`prs_rows`); so print(p) is a canonical code for every legal p (`cod_print`), and the canonical codes are exactly the tapes print(p) (`cod_iff`) [Lean, no second reader]. Proof on paper: `PROOF.md` [hand; written before the Lean proof, which follows it].

## 1. Weak or missing

* **Nobody else has read this.** `PROOF.md` and the Lean modules are by one session. No definition is new, except auxiliary ones; the statements use only `Leg`, `RR`, `cp`, `prs`, `prt`, `Cod`, `stm`, which second readers (sessions of the same model) have read.
* `prt` prints the canonical source, not p itself. So `cod_print` is about Stem ++ R₀(can p). For Stem ++ R₀(p) with p not canonical only `parse_value` is claimed: it is recognized, with the value of p. It is a canonical code only if R₀(p) = R₀(can p).
* `unique_reading` is about the values p⟨k⟩ (`cp`), not about the sources: a tape can have several sources (raise seed and seed already). That the reading itself is unique, as a statement about sources in one normal form, is proved only inside the proofs (`move_eq`, `blocks`) and tested below; there is no Lean theorem with this wording.
* Nothing here is needed for the theorem that KT(Σ) implies well-ordering of the codes, and nothing is said about strength. There is no statement on ranks.
* The statement for ℕ was known (`cod_prt_std`, with ranks). `Meth2.lean` derives it from `cod_print`.
* The computation tests the text of the definitions in Python (`audit-mixed/scratch/sec2.py`), not the Lean definitions.

## 2. What the library's proof uses ranks for

Only to compare values: a tape has one rank, and the value of a source determines this rank. It is not a measure for an induction. No syntactic order is needed in its place either: the sources of one tape have the same value because they are the same reading. They differ only in raises in front of a seed, in which kid of the list a letter names if several have the same rows (or one is named twice), and in kids that no letter names.

## 3. The proof in short

The first entry of a row, and in one case the fourth, decide everything. A renamed second piece or kid has no row that begins with 3, and each piece T_k, and each block of a kid, begins with such a row; so a second piece ends at the first such row (U.4). A kid can also be followed by a link; a kid that went on instead would have a row (0,·,·,3,…) after its first row, and no tape has one (U.2, U.5). The level is read off at the row number |T_a|+4 (U.3). The one lemma with a real induction is U.6: inside a section of a tape, after its base, there is no other place where a move could begin.

## 4. Modules (additive, 1537 lines)

`RoadWeakBaseUrdList` (lists, rows, renamings), `UrdRow` (U.1, U.2), `UrdSum` (U.7), `UrdRead` (U.3 to U.6, Theorem U), `UrdParse` (Theorem A; it does not import `UrdRead`), `UrdCode` (`leg_can`, `parse_value`, `cod_print`, `can_print`, `cod_iff`, `cLt_print`). All inductions are strong inductions on a number for Π⁰₁ formulas (`strong1` to `strong5`).

## 5. Checks

* Official build of `RoadWeakBaseUrdCode`: exit 0, 5876 jobs. Kernel replay of the six modules: exit 0 (`scratch/kernel2.log`). `scratch/Meth2.lean`: the statements written out, the theorem on ℕ from `cod_print`, two different sources of one tape; axioms propext, Classical.choice, Quot.sound.
* `scratch/Src2.lean`: the proofs use 32 modules of the project, all `RoadWeakBase*`, and no constant with "rank" or "Ordinal" in its name.
* [computation] `scratch/uread.py`: 13,535 legal sources (those of `finite-rest`, and 4,404 with longer words, more kids and more raises), each at the levels 0 and 1, tapes with at most 1500 rows: 25,229 pairs (source, level), 12,009 different tapes, 1,223 of them with several pairs; all pairs of one tape had the same value and the same reading, also at different levels. U.2 held in all of them.
* [computation] The same program lists ALL ways to read a tape (each first piece, each length of the second piece and of a kid, each link, each level), not only the first that succeeds: 1,241 tapes with at most 170 rows, exactly one reading each, that of the source.
* [computation] `scratch/nest.py`: U.6 on 2,122 tapes with at most 300 rows: the beginnings are exactly the 3,495 that belong to the source.
* A shorter run of `uread.py` (600 and 120 rows) was finished before the Lean work; the runs reported here finished during it.
* [computation, by another session] `../kruskal-link/scratch/reading2.py`, with a program written from the paper text: 25,814 sources, 215 different tapes, no exception, and print(p) always a canonical code. Reported to me by its author; not rerun by me.
