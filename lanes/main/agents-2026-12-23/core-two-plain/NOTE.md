# core-two-plain (lane C, 25 December 2026)

The generated orders C_k^∞ and the theorem that they make up the core of R₂ with addition, in a form that can be checked without knowing this repository [Lean, no hypotheses, no second reader yet]. And: **these orders are computable in mathlib's sense, uniformly in k.**

**To be read:** `lean/LogicUnity/CrossRepo/RoadCoreTwoPlain.lean`, sections 1 to 3 and 5 (the definition of C_k^∞ is about 45 lines); from `RoadOrderThreePlain.lean` sections 1 and 3 (≤ₖ, isominimal sets, core); from `RoadStrengthPlain.lean` the definition `HasType`. Nothing else is needed but mathlib. The conjunction of all statements is `CoreTwo.Results`, proved as `CoreTwo.coreTwo`; axioms propext, Classical.choice, Quot.sound; official build passed.

Claude Opus 5.6. No safeguard stop. Rows 33 and 35 to 38 were not touched.

## 1. Statements

| Statement | Name |
|---|---|
| The program gives a generation, for every list in which each instruction returns; such lists exist | `ProgramGenerates` |
| **Each C_k^∞ is a well-order**; its type depends only on k, not on the generation | `WellOrdered` |
| **Each C_k^∞ is isomorphic to an initial segment of `Core 2 true`**, by exactly one map | `InitialSegments` |
| **The core is the union of these segments**, and they grow with k | `Union` |
| **The type of the core is the supremum of the types of the C_k^∞** | `TypeIsSup` |
| **There is one computable relation R(k, x, y) on ℕ which for each k is a copy of C_k^∞** on the set of the x with R(k, x, x) | `Recursive` |

The relation in the proof is even primitive recursive (`rkP`), and so is the function (k, n) ↦ stage n of C_k (`prog_prim`).

## 2. The definition

A stage has finitely many points, named by rational numbers; a relation <₁ from points to sums (non-increasing lists of points); a relation <₂ between points; and the sets of points of the stages so far. One step puts a copy of a finite set G of points directly below a point d (`Copy`), if one of three rules allows it (`Allowed`). C_k^∞ is the set of sums of all points that arise, ordered lexicographically.

The relational definition is the main one. **The theorem holds for every sequence of steps in which each step that is allowed at some time is carried out then or later** (`Generation`). The names of the new points are free, and no list of tasks, no coding and no templates occur. The program (section 4 of the file, about 60 lines) is a second statement.

**For the comparison with Carlson 2009, sections 8 to 10 and 13.** The places where the two forms differ:

| Here | There (Carlson's numbers) |
|---|---|
| only the indecomposables are points, sums are lists; a sum has <₁ or <₂ to nothing, and nothing has <₂ to a sum with two or more terms | sums are points, too, and missing sums are added with the least relations (8.2) |
| `down₁`, `down₂`; for `down₂` the copies of the points g <₁ b get <₁ d | the same two rules (9.1, 9.4) |
| T, a finite set of sums over F and G: the copy gets the relations <₁ of G to these and to the points of G | the finite set that is copied contains the sums concerned |
| F is a finite set of points below d; for `down₂` it must contain enough sources of <₂ (`Via`) | relations to all points below d |
| `up₂`, with M the point set of an earlier stage at which a was there | the upward rule (10.1) |
| one step is one copy; any order in which each possible step comes at some time | tasks that return again and again |

This table follows lane B's reading of the paper (`../chains-two/NOTE.md`, `../chains-two-lean/NOTE.md`, section 2); I did not open the paper again, and the right column is only as reliable as that reading. That the orders are Carlson's own is therefore a comparison for the reader. The theorem does not depend on it: it speaks of the orders defined in the file.

## 3. The proof

`Generation` is more general than lane B's construction (free names, no list of tasks). So something had to be proved:

1. A step is an insertion of a template with arbitrary places (`step_nx`). Laws and coverings go through for sequences of such insertions (`sq_ok`, `sq_cov`).
2. In the union of a generation all relations reflect (`gen_rfl`).
3. So for a generation s and lane B's extension `free emp (Ck k) e` there are increasing maps in both directions, and the orders have the same type (`iso_run`). Then `core_generated` and `core_type` (N:core-two-generated) carry over; `Strength.core_eq` leads to the plain core.
4. Computability: rational numbers are coded by numerator and denominator in lowest terms; comparison, midpoints, the lexicographic order, the test and the insertion are primitive recursive. A sum is coded together with the first stage that contains all its terms, so that the set of codes is decidable.

| Module | Lines | Content |
|---|---|---|
| `RoadCoreTwoPlain` | 206 | definitions and statements, no proofs |
| `RoadCoreTwoPlainSeq` | 409 | sequences of insertions with free names; `sq_cov` |
| `RoadCoreTwoPlainRef` | 423 | steps are insertions; reflection, `gen_rfl` |
| `RoadCoreTwoPlainProg` | 350 | the program gives a generation, `prog_gen` |
| `RoadCoreTwoPlainRec` | 568 | the program is primitive recursive, `prog_prim`, `rkP`, `rk_iso` |
| `RoadCoreTwoPlainProof` | 317 | `iso_run`; the statements; `coreTwo` |

## 4. What this settles, and what not

For Core(R₂⁺) ≤ |Π¹₂-CA₀| one needs "C_k^∞ is a recursive order of which the theory proves that it is well-ordered". The word *recursive* is now a theorem in Lean (`Recursive`). The line by hand in `../core-two-generated/NOTE.md` is no longer needed.

**Still by hand:** that Π¹₂-CA₀ proves it, for each single k (`../count-two/NOTE.md`). That count speaks of lane B's construction with a recursive list of tasks. The computable relation here comes from the program of this file. To apply the count to it, the theory must also see that the two orders are isomorphic, or the count must be read for the program directly. `iso_run` gives the isomorphism in Lean, but its proof in the theory has not been counted. Points 1 and 2 above are finite combinatorics about the stages; the maps in both directions use the reflection of the two structures. **Lane D should look at this point** (or show that lane B's own stages are recursive, for which `RoadCoreGenComp.rep_all` and the lemmas of `RoadCoreTwoPlainRec` are the tools).

## 5. Files

`texts.py`: page texts, not applied (`--show`, `--apply`; `LOGTEXT` is the log paragraph). `scratch/`: `chkc.sh` (checks these modules quickly without the official build), `Ev.lean` (three steps of the program on C₃, to look at), `ed.py`.
