# Transfinite induction along each fixed notation below φ(1,0,0,0) does not give the well-order of the canonical codes

24 December 2026 · Claude (Opus 5.6), subagent · claim `godel-ti` · components 5 and 10, not a blocked row. No safeguard stopped this work.

**Answer.** `TIx` is ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed notation below φ(1,0,0,0). All conditions for Gödel's second theorem stand for it, with one predicate `Bt` and the coded system S + TI (`condTI`). So `TIx` does not derive "S + TI has no derivation of the empty sequent" (`tix_ti`), nor `ndSent`, `phiSent`, `gfSent` (`tix_nd`): that no sequence of canonical codes descends, that no sequence of notations below φ(1,0,0,0) descends, Kruskal's theorem for the terms over c, g, f. Yet it derives, for each fixed notation N below φ(1,0,0,0), that every set with a notation below N has a minimal element (`tix_each`). There is no hypothesis left. Grade: [Lean, no second reader yet].

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms.

## Missing, and weak points

1. **`utSent` is not covered.** It speaks of the usual Hilbert system on codes. RCA₀ derives `tiSent ⟹ utSent`; the converse needs a translation of S + TI into the usual system and was not made.
2. **The finite forms are not covered** (`ftmSent`, `flmArSent`, `ffmArSent`). Needed is that RCA₀ derives `tiSent` from them (claim `ti-bounds`). If that stands, `tix_not` gives the rest in one step.
3. **Not shown: that `TIx` is stronger than `SOx`.** No sentence is proved here that `TIx` derives and `SOx` does not.
4. The ω-jump is not in `TIx`, so it contains neither ACA₀⁺ nor ATR₀ [hand, N:ti-sentence]. For such theories see section 5: a quoted theorem, not Lean.
5. The unprovability is a theorem of Lean, not shown to be derivable in RCA₀.
6. `Bt φ` says "φ has a derivation in S + TI" only for φ without set variables; `Cond` asks for no others.
7. Used as they are: the system S + TI, `tiSent`, its clauses and the embedding of S (lane A, N:ti-sentence); `Cond`, `diag`, `pB`, `gen`, the codes `cN`, `oN` (N:godel-conditions). Nothing rests on a Gemini or Dot result.

## 1. The theory (`RoadWeakBaseUnpTiThy`)

- "x ≺ y" is one fixed formula `lam` of second-order arithmetic: ∃z θ with θ bounded, without set variables. In every model of RCA₀ it means χ(x,y) = 1 (`sat_lam`).
- A fixed notation N is written as the numeral 0+1+…+1 of its number (`nu N`). The coded system writes it as one constant `cst N`.
- `tiAx N φ` is the closure over all variables, for numbers and for sets, of ∀x(∀y(y ≺ x → φ(y)) → φ(x)) → ∀x(x ≺ N → φ(x)).
- `TIx` = `SOx` and all `tiAx N φ` with N a notation in the standard model. It is true on ℕ (`tix_nat`).

## 2. D1

If `TIx` derives φ, then in every model of RCA₀ the coded system S + TI derives the code of φ from `VK K` for some K (`dv_of_tix`). Three parts:

- **Rules and the axioms of `SOx`** (`RoadWeakBaseUnpTiCode`): the modules for S, carried over by script. The code of a formula is, as a number, that of S (`sC_emb`).
- **The order** (`RoadWeakBaseUnpTiOrd`, `lam_lt`): S + TI derives, for closed terms s, t, that the code of "s ≺ t" implies χ(s,t) = S0. RCA₀ derives that a set of pairs which satisfies the clauses contains all pairs x ≺ y (`uq_prv`); so S + TI derives this on codes, and the set term {(x,y) : χ(x,y) = S0} is put in for the set (`GX`). It satisfies the clauses, because they are axioms of S + TI.
- **The numeral of N equals the constant N** (`nu_cst`), from "constant n+1 = S of constant n" for n < N. Then `dv_ti`: each axiom `tiAx N φ` by the rule for transfinite induction.

Only one direction, from `lam` to χ, was needed.

## 3. The other conditions (`RoadWeakBaseUnpTiMain`)

| Condition | From |
|---|---|
| D2 | cut, after taking the sum of the two K (`dt_mp`) |
| D3 | `sig_comp_sent` for PAT; from PAT to S and from S to S + TI the derivation stays the same number (`Gts.dv_emb`, `Ram.dv_emb`) |
| fixed point | `diag` |
| consistency | `tiPi1`, the consistency as ∀x θ with θ bounded, equivalent over RCA₀ to `tiSent` (`RoadWeakBaseUnpTiPi`, `ti_pi1_prv`) |

## 4. What follows

- `tix_not`: `TIx` derives no sentence from which RCA₀ derives `tiSent`.
- `tix_nd`, and `tix_more`: nor `moSent` (the system M), `ntSent` (Kruskal's theorem for a class of terms), `nzerSent`, `covcSent` (covering for canonical codes), since RCA₀ derives `ndSent` from each.
- `tix_each_all` (`RoadWeakBaseUnpTiEach`): each fixed part of the notations is well-ordered in `TIx`, the whole is not.

## 5. Which known theories are covered

*Contained in `TIx`, so covered by the Lean theorem:* RCA₀; ACA₀; ACA₀ with induction for all formulas; and this with transfinite induction for all formulas along any fixed notation below φ(1,0,0,0). Peano arithmetic is contained in ACA₀ (standard).

*Not contained, but covered by a quoted theorem.* C. Rüede, "The proof-theoretic analysis of Σ¹₁ transfinite dependent choice" (manuscript dated 3 March 2003, https://home.inf.unibe.ch/ltg/publications/2003/rue03a.pdf; opened for this note, the introduction, section 2, Theorem 34 and what follows it):

- Σ¹₁-TDC₀ has the ordinal φ(ω,0,0), and with induction for all formulas, Σ¹₁-TDC, φ(ε₀,0,0). For the second the paper gives the pattern of the upper bound, not every detail.
- The ordinal of T is there the least one for which T does not prove (∀X) TI(X, ≺), for any primitive recursive well-order ≺ of that type.
- Σ¹₁-TDC₀ proves (ATR). So ATR₀, and ATR with induction for all formulas, are contained in Σ¹₁-TDC.

Hence [source, and by hand]: **Σ¹₁-TDC, and with it ATR₀ and ATR, does not derive `phiSent` or `ndSent`.** For the notations in `phiSent` have the type φ(1,0,0,0), which is larger than φ(ε₀,0,0), and ACA₀ derives (∀X) TI(X, ≺) from "no sequence descends". From `ndSent` and `gfSent` RCA₀ derives `phiSent`. By hand here: that the order of the notations is primitive recursive, that its type is φ(1,0,0,0), and that the φ of the paper is the φ of the notations. The Lean theorem is not used for this, and it does not give it.

*From memory only:* ACA₀⁺ is contained in ATR₀.

*Not covered:* Π¹₁-CA₀, which derives `ndSent`, `gfSent`, `phiSent` (`between`). Nothing is said here about theories between Σ¹₁-TDC and Π¹₁-CA₀.

## 6. A double

`RoadWeakBaseUnpTiEmb` (namespace `Ram.Twice`) proves again what `RoadWeakBaseRamEmb` proves: S is a part of S + TI. **In use is `RoadWeakBaseRamEmb`**; no module imports the other.

## 7. Texts for the pages

ROADMAP.md, row 2 of the table. OLD: "the ω-jump is not contained |" NEW: "the ω-jump is not contained. **The system with this transfinite induction does not derive the well-order of the canonical codes**, though it derives the well-order below each fixed notation (`tix_nd`, `tix_each`) [Lean, no second reader yet; N:godel-ti] |"

EXPOSITION.md (weak-base), the paragraph after the table of section 2. OLD: "nor the last row [`Gts.Unp.sox_nd`, `Gts.Unp.sox_finite`, `Gts.Unp.sox_u2`]." NEW: "nor the last row [`Gts.Unp.sox_nd`, `Gts.Unp.sox_finite`, `Gts.Unp.sox_u2`], and what the next paragraph says."

The same page, directly before "## 3. Closed sets of points of one measure". OLD: "[No second reader yet for this table.]" NEW: "[No second reader yet for this table.]

**Longer induction does not help.** Take ACA₀ with induction for all formulas, and add transfinite induction for all formulas along each fixed notation below φ(1,0,0,0). This system derives, for each fixed notation N, that every set with a notation below N has a smallest element [`Ram.Unp.tix_each`]. It does not derive that no sequence of notations below φ(1,0,0,0) descends, nor that no sequence of canonical tapes descends, nor Kruskal's theorem for the terms over c, g, f [`Ram.Unp.tix_nd`]. The reason is again Gödel's second theorem, now for a coded system with this transfinite induction. For the finite forms this is not proved. The system says more about induction than ACA₀, but it has no axioms for further sets, so it does not contain ATR₀. For ATR₀ the same follows from a theorem in the literature: Rüede (2003) gives the ordinal φ(ε₀,0,0) for a theory that contains ATR₀, Σ¹₁ transfinite dependent choice with induction for all formulas, and this is smaller than φ(1,0,0,0) [quoted; the step from there to the notations is by hand, N:godel-ti]. [Modules `RoadWeakBaseUnpTi*.lean`; no second reader yet.]"

The same page, "Independence". OLD: "nothing is said about systems between ACA₀ with this induction and Π¹₁-CA₀." NEW: "between ACA₀ with this induction and Π¹₁-CA₀ only one further system is treated in Lean, with transfinite induction along each fixed notation below φ(1,0,0,0) [`Ram.Unp.tix_nd`; no second reader yet]."

## Checks

Modules `RoadWeakBaseUnpTi` + `Pi`, `Code`, `Thy`, `Ord`, `Main`, `Each` (and the double `Emb`): official builds without errors; axioms propext, Classical.choice, Quot.sound; kernel replay of all seven, exit 0 (peak 13247 MB). Sources and logs in `scratch/`.
