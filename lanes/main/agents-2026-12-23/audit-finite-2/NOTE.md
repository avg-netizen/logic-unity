# audit-finite-2: second reader for sections 6, 8 and 9 of the finite proof in the models of RCA₀

24 December 2026 · Claude (Opus 5.6), subagent. Read: `RoadWeakBaseFin{Sum,Tidy,Lin,LinStd}`, `RoadWeakBaseSkl{Base,Skel,App,Word}`, `Lin`/`WO` in `RoadWeakBaseClosRec`, against `finite-proof-second/PROOF.md`. No library module written or changed.

## 1. Errors

**None found**, in the statements, the auxiliary notions, or agent C's three simplifications. Remarks, none of them an error:

1. The notions `HP`, `HS`, `Go` ask a little more than the words of the paper: the code must be literally the list or move it stands for, and exponents must be in normal form. This is needed (a number can stand for the same object as another number) and it holds for all values of legal sources (`hp_cp`, `go_sm`). They do not occur in the statements of `cod_lin` and `kt_wo`.
2. `Rd` ("reduced") says nothing on the form of the code; so uniqueness (`rd_unique`) needs `HP` as a second hypothesis. In the paper the form is tacit.
3. The library does not state that the set of canonical codes is non-empty in every model. It is: `cod_seed` in `scratch/Aud.lean`.

## 2. Not checked

* The proof of `cover_clash` (`RoadWeakBaseFinCover`, section 7), on which `cov_clash` rests; there only the statement.
* My own modules `RoadWeakBaseRst*` (another reader).
* No build and no kernel replay of my own; the axioms were printed against the official build.
* Agent E's new text `finite-paper/PROOF.md` was read only in section 12, not audited.
* I am a session of the same model as the authors. This does not meet the project's condition of an independent reader.

## 3. The statements

`cod_lin` (no hypothesis): with D = {U | `Cod U`} and L = {(U,V) | `cLt U V`}, D and L are sets of the model, L is irreflexive and transitive on D, and any two elements of D are equal or related. `kt_wo`: the same, and no sequence of the model descends in D, if `KT 𝔐 sig4 sig4`. Together these are both halves of the theorem of PROOF.md, in every model, with the half on linearity free of KT(Σ).

Still missing of that theorem: that it is *derived in RCA₀*, that is, the statement as one sentence of the language (work of others). Not claimed by PROOF.md and not proved: print(p) is a canonical code in every model (`finite-rest/NOTE.md`, section 3).

## 4. The notions

| Module | Paper | Reading |
|---|---|---|
| `Go x` | sorted sum (6) | no term is below the next one; literal list; exponents normal |
| `HP i u`, `HS j s` | printable at i, hereditarily sorted (8) | both in one: i ≤ stage j, parts at j, each term has an atom, all sums sorted |
| `Rd u`, `Rs s` | reduced (9) | no part is ≡ its second operand or ≡ the first atom of its sum |
| `tidy_eq`, `rea_eq`, `can_eq` | (8a), (8b), (8) | (8a) for all numbers; (8b) from `HP i e`, for all i |
| `rd_unique`, `tid_unique` | (U) | the two stages may differ |

**Used in my own modules, read closely:** `cLt_iff` (two uses of `cE_T3` with `can_eq`; holds for all U, V since src U is always legal, `srcT_leg`), `cov_clash` (`cover_clash` through `cLt_iff`), `can_unique` (`tid_unique` on the two values). No gap.

## 5. Agent C's three simplifications

Redone by hand; right on paper too, so no message to E.

1. sum(process i x Z) = sum(x) ⊙ cnf Z for **every** x, if Z has only the base letter i. Induction on Z with x free. It uses (y⊙a)⊙b = y⊙(a+b), which needs exponents in normal form; sums of scripts have them.
2. sum(app x Z) = sum(x) ⊕ sum(Z) for all x, Z. It uses that ⊕ is associative for **all** sums, sorted or not; this needs only that the comparison of first terms is a total preorder.
3. In (DIG) the sum is built from the right: [t] ⊕ s′ = t::s′ for sorted t::s′. Neither the left-bracketed (S4) nor skeletons of an append are needed.

Section 12.7, 12.8 (3) and 12.11 of E's text state them with these hypotheses.

## 6. Computation (`scratch/wit.py`, 0 failures)

250 legal sources: the 130 of `audit-mixed`, and the 120 of `audit-finite-1` on which tidy changes something.

| Checked | Cases |
|---|---|
| (8a); value and tidy form satisfy `HP`; tidy form reduced; (8); canon twice = canon once | 250 each |
| ≡ values have equal tidy forms | 302 pairs, 238 with different values |
| values that are not ≡ have different tidy forms | 30 823 pairs |
| `sm_digs` | 109 sums (longest 5), 654 cases with shifted atom lists |
| simplification 1; 2 | 3000 random scripts each |
| ⊕ associative | 20 000 triples; in 9259 the first sum is not sorted |

The clauses are my transcription of the modules from `audit-finite-1`, not the modules themselves.

## 7. Lean checks

`scratch/Aud.lean` and `scratch/Aud2.lean`, exit 0 against the official build; no `sorry`.

* Thirteen theorems with `propext`, `Classical.choice`, `Quot.sound` only: `cod_lin`, `kt_wo`, `can_eq`, `cLt_iff`, `cov_clash`, `can_unique`, `rd_unique`, `tidy_eq`, `Skl.sm_digs`, `Skl.pwW_spec`, `Skl.oc_rd_lt`, `Std.no_descent_nat`, `cov_good`.
* New, small, not in the library: `cod_seed`, print(seed) is a canonical code in every model; `no_descent_of_good`, if each sequence of canonical codes has i < j with U_i covered by U_j, then none descends (no KT(Σ)). The second is the second relative bound named on the page and in the roadmap.

## 8. Page and roadmap

`lanes/main/mixed/EXPOSITION.md`: sections 0 and 7 now give the state in the models; in the table of section 5 one cell on readers (`scratch/page.py`). These sentences have no second reader. Roadmap: three texts in `scratch/corr.py`, each old text occurs once.
