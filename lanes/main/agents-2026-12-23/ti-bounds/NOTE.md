# ti-bounds: size bounds for the reduction of S + TI, and what the finite statement gives

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1911-claude-opus56-ti-bounds.md` · component 5. No safeguard stopped this work.

S + TI: the coded sequent system for ACA₀ with induction for all formulas and transfinite induction for all formulas along each notation below φ(1,0,0,0) (`RoadWeakBaseRam*`). `TIx`: the corresponding theory (`RoadWeakBaseUnpTiThy`).

**Answer.**
1. *The bound holds* [Lean]. The weight of the i-th tree is at most 2^(k^(i+1)), k from the given derivation (`seq_wg`).
2. *So the finite forms reach S + TI* [Lean]. RCA₀ derives `ftmSent ⟹ tiSent` and `ftmSent ⟹ utSent`, the same from `fndSent` and from `flmArSent`.
3. *With Gödel's second theorem for `TIx`* (N:godel-ti, `tix_not`): `TIx` derives none of `ftmSent`, `fndSent`, `flmArSent` (`tix_finite`) [Lean].
4. *More than freedom from contradiction* [Lean]. RCA₀ derives: by `fndSent`, each sentence ∃x θ, θ bounded, that has a derivation in S + TI is true; also for ∀y ∃x θ and with a parameter.

## Missing

1. **The exact strength is not reached.** Expected is 1-consistency of T = ACA₀ + {"the codes below c are a well-order" : c a canonical code} (N:finite-strength, section 2). Points 3 and 4 are for notations below φ(1,0,0,0) only, not for all canonical codes. The converse direction (finite statement from a truth statement) is only a proof by hand, N:finite-strength.
2. One theorem for each θ, not one sentence for all θ.
3. That `TIx` does not derive `utSent` is not proved: only `tiSent ⟹ utSent` is known.
4. Point 4 is for the sequent system S + TI on codes, not for the usual axioms and rules on codes.
5. No claim that some function is not provably total in `TIx`.
6. The value of k is not optimised; nothing is said about a smaller bound.

## 1. How the number m of the premise is bounded

The step for transfinite induction puts in a premise for each m ≺ n. From m ≺ n alone no bound for m follows: codes below n can be arbitrarily large. The bound comes from elsewhere. The descent follows one premise only, and its m is the number that the reduction asks for:
- it is 0 at an empty end sequent;
- at a cut it is the witness of the other side, the value of a closed term of the derivation (`wit`), as in the step for ∀.

So m ≤ V, where V = (R+c₀)^(32^D) bounds the values of the terms (D for the derivation, R for the largest number in the tree). A notation with code m has at most m terms (`lv_le`). So the nodes with a number get the weights d + n + 2 (`sT`, `sW`) and d + m + 3 (`sU`), and the old recursion for R and the weight goes through (`step_wgT`, `step_wg`).

**From notations to terms.** The number of rows of the code of φ(a,b,c) is not linear in the number of terms, because the rows of a, b are repeated. The number of symbols over c, g, f is: 16·lv x + 6 (`si_ph`). So the general lemma `Feq.slow` applies to terms directly, and the notations below φ(1,0,0,0) get their finite form `Fnv` from `ftmSent` (`fnv_of_ftm`).

## 2. Theorems [Lean]

Namespace `Ram.Tib`, modules `RoadWeakBaseTib{Code,Tree,Desc,Sen,Path,Val,Main}.lean`.

| Name | Statement |
|---|---|
| `step_wg`, `seq_wg` | one step; 3·(weight of the i-th tree) ≤ 2^(k^(i+1)) |
| `lv_tO` | the notation of a tree has at most 3·weight terms |
| `fnv_of_ftm` | `Fin3 Tgf` (what `ftmSent` says) gives the finite form for notations below φ(1,0,0,0) with at most 2^(k^(i+1)) terms |
| `ftm_ti_prv`, `fnd_ti_prv`, `flm_ti_prv` | RCA₀ derives `tiSent` from `ftmSent`, `fndSent`, `flmArSent` |
| `ftm_ut_prv`, `fnd_ut_prv`, `flm_ut_prv` | the same for `utSent` |
| `tix_finite` | `TIx` derives none of the three |
| `safe_desc`, `no_safe` | no derivation in S + TI has an end sequent that lies in a set of false formulas (`Safe`) |
| `dv_true` | in every model of RCA₀ with `Fin3 Tgf`: if ∃x θ at closed terms with values v has a derivation in S + TI from a valid list of axioms, it holds at v |
| `ftm_sound`, `fnd_sound`, `fnd_sound_all` | RCA₀ derives `fndSent ⟹ (Bt (∃x θ) ⟹ ∃x θ)`, also for ∀y ∃x θ |
| `ftm_sound_iff` | with ⟺ in place of the last ⟹ |
| `ftm_rfn`, `fnd_rfn` | RCA₀ derives `fndSent ⟹ Rfn θ`; `Rfn θ`: ∀y ("∃x θ(x, numeral of y) has a derivation in S + TI" ⟹ ∃x θ(x, y)); `tru_Rfn` |

Point 4 needed one change against PAT (N:finite-strength, section 4): the trees for C, ¬C do not record the numbers in C, so the number of the chosen false part is not bounded by the code of the formula. Now a set of false formulas must have a false part with a number m ≤ (S+p)^C, where S bounds the numbers put in so far and p, C are constants (`Cls`). For bounded θ this holds, since terms are polynomials (`tm_pw`, `fam`).

**Checked.** Official build passed (7237 jobs, exit 0). Axioms of the main theorems: propext, Classical.choice, Quot.sound (`scratch/ax.txt`, `scratch/ax2.txt`). No second reader yet.

**Rests on.** A's S + TI (`RoadWeakBaseRam*`), D's codes and Gödel theorem for `TIx` (`RoadWeakBaseUnpTi*`), N:finite-sets, N:finite-equivalence, N:finite-strength.

## 3. The next step

Replace S + TI by the system with transfinite induction along each canonical code (target `ti-codes`, `RoadWeakBaseRac*`, in progress). If its reduction has the same steps, the files here carry over with the names changed; new would be the weights of its notations. That would give `fndSent` ⟹ truth of the derivable sentences ∃x θ for the coded version of T [hand, expectation].

Texts for the pages: `texts.py` (checks; `--apply` for the main thread).
