# ti-codes: transfinite induction along each canonical code

RCA₀ derives: if no sequence of canonical codes descends (`ndSent`), then second-order arithmetic with comprehension for formulas without quantifiers over sets, induction for all formulas, and transfinite induction for all formulas up to each fixed sum N of the comparator derives no contradiction. The canonical codes embed in these sums, and the sums in the codes, with the same order.

## Missing

- **N is a sum of the comparator, not a code string.** In every model of RCA₀ each canonical code c is such a sum (`cx c`), each sum x has a canonical code (`codT x`), and both maps keep the order in both directions (`cx_lt`, `cLt_sh`) [Lean]. For each fixed code c of ℕ and each fixed formula φ of the language, the coded system derives transfinite induction for φ along the strings below c (`dv_code_ti`) [Lean]. For all codes and all formulas of the coded system at once, also nonstandard ones, this is only [hand]. So there is no sentence `ndSent ⟹ …` about a coded system whose rule itself has the code strings.
- **That each true instance m ≺ n, or ¬ m ≺ n, for constants is derivable in S + TI from the clauses is only [hand]** (Section 2). In Lean: a function of a model of RCA₀ that satisfies the clauses has the value 1 exactly for m ≺ n (`sat_iff_lt`, `sat_unique`).
- That arithmetic can define χ and prove the clauses is not shown. So the step to a system without the symbol χ, such as T of N:finite-strength, ACA₀ + {"the codes below c are a well-order" : c a canonical code}, is not made here.
- **Sharpness**: shown is that each initial piece of the order is derivable and the whole is not (Section 5). Not shown: that T of N:finite-strength is the system that belongs to `ndSent`; there this is [hand, with sources]. The finite forms are not treated for this system here.
- The usual system has a constant for each number, with the axioms c_{n+1} = S c_n, as in N:ti-sentence.
- No implication from `ftmSent` or `flmArSent`. No ω-jump.
- Nothing here says how strong the system is. No second reader yet.

## 1. Two systems

- **`RoadWeakBaseRac{Sum,Trm,Fml,Drv,Tre,Red}`**, namespace `Rac`: N is a code string, ≺ the order `cLt`. The reduction is there (`s_of_ht`), for any list V of valid sequents. No list V that fixes ≺ is given, and no sentence. The modules `RoadWeakBaseTibC*` (N:ti-bounds) use this system.
- **`RoadWeakBaseRas*`**, namespace `Ras`: N is a sum of the comparator (`Vn`), ≺ is `vLt`. V has the clauses that define ≺. The sentences are about this system.

*A plan that does not work.* First V was to be the true closed instances of ≺ and the laws of a linear order. This does not fix ≺: each finite part of V also holds for a finite order, and for a finite order transfinite induction follows from induction. So the absence of a contradiction would say almost nothing about transfinite induction along the codes [hand]. It is not used.

## 2. The clauses for ≺ [Lean]

The parser of the code strings has too many parts to be written as clauses here. The comparator of the sums has few.

- `RoadWeakBaseRasTab`: a small language of expressions (`Pg`): the argument, numerals, S, pd, pairs and their parts, "if a < b then c else d", and calls of functions. With it 12 functions are given by recursion equations (`bd`): the comparisons of expressions, of sums and of exponents, their scans, "x is a sum" with its parts, and number 11, "x and y are sums and x is before y". `fs_bd`: the functions of the project satisfy the equations.
- χ(x, y) is 1 exactly if x and y are sums and x is before y (`chi_one`). No sum is before 0, so χ(x, 0) is free: there χ has a table, χ(⟨e, x⟩, 0) = 2 + the value of the expression e at x.
- `RoadWeakBaseRasCla`: **`cla`** has for each expression in the bodies one to three clauses with variables ("the value of S e is the value of e, plus 1"; a call is the value of the body at the argument), and six more; together 1587, with repetitions. The six: x ≺ y is the value 1 of the function number 11, congruence of χ, ≺ is irreflexive and transitive. `VK K` is these and "the constant n + 1 is S of the constant n" for n < K. **`sat_chi`, `val_VK`**: all are valid.
- `RoadWeakBaseRasUni`: **`sat_iff_lt`, `sat_unique`**: a function E of the model that satisfies `cla` has E x y = 1 exactly where χ has, and E x y = χ(x, y) for all y ≠ 0. At y = 0 this is stated only for the entries of the function number 11 (`rt_all`).

*Closed instances* [hand]: for constants m, n the proof of `sat_iff_lt` uses finitely many instances of the clauses with constants; each comes from its clause by ∀ and cut, and the terms in it are computed with the axioms for S, +, · and the constants below K.

## 3. The heights [Lean]

`RoadWeakBaseRasSum`: natural sum of the sums of the comparator (`vs`), and one atom in place of ω^(a+1) (`vw`) and of ε_(a+1) (`ve`), with the laws that the reduction needs. The type is not left: the operations go from sums to sums, so no bound c′ is needed. **`no_desc`**: a descent of sums gives a descent of canonical codes. Then `Trm, Fml, Drv, Tre, Red` are made by script from the modules `Ram`.

## 4. The sentences [Lean]

- **`nd_tc_prv`**, `gf_tc_prv` (`RoadWeakBaseRasSnt`): RCA₀ derives `ndSent ⟹ tcSent` and `gfSent ⟹ tcSent`; `tcSent`: for all K, S + TI has no derivation of the empty sequent from `VK K` (`tru_tcSent`).
- **`nd_uc_prv`**, `gf_uc_prv`, `tc_uc_prv` (`RoadWeakBaseRasHilSen`): the same for the usual system, a Hilbert calculus without set terms, with comprehension and transfinite induction as axioms (`ucSent`, `tru_ucSent`). `ucSent_nat`: `ucSent` and `tcSent` are true on ℕ.
- `hder_cx`: for each canonical code c, transfinite induction up to `cx c` is an axiom, for each formula A(x). Controls: `comp_prv`, `ti1_prv`, `comp_not`.

## 5. Each initial piece, but not the whole [Lean]

By script from D's modules (N:godel-ti), with changes where the order enters.

- **`TCx`** (`RoadWeakBaseUnpTcThy`): ACA₀ with induction for all formulas, and transfinite induction for all formulas up to each sum N of ℕ. True on ℕ (`tcx_nat`); the order is well-founded there because no sequence of canonical codes descends (`wf_std`).
- **`condTC`** (`RoadWeakBaseUnpTcMain`): all conditions for Gödel's second theorem, with the coded system S + TI. Hence **`tcx_tc`**, **`tcx_nd`**, `tcx_more`: `TCx` derives neither `tcSent` nor `ndSent`, `gfSent`, `moSent`, `ntSent`, `nzerSent`, `covcSent`.
- **`TDx`** (`RoadWeakBaseUnpTcCod`): the same with transfinite induction along each fixed canonical code; no sum occurs in its axioms. `TCx` derives these axioms (`tcx_code_ti`). **`tdx_all`**: `TDx` derives "no sequence of canonical codes before c descends" for each canonical code c of ℕ, and derives neither `ndSent` nor `gfSent`. So the statement about the theory needs no passage from sums to codes; only the coded system behind it has sums.
- `tcx_each`: every set with a sum below N has a smallest element, for each fixed N.

*The step that is new against N:godel-ti.* The clauses use values of χ other than 1, namely the table. So in place of the set {(x, y) : x ≺ y} the graph {((x, y), χ(x, y))} is put in for the set variable (`GX`, `tot_dv`, `fnc_dv`, `cls_dv`), and RCA₀ derives: the graph of a function that satisfies the clauses contains ((x, y), 1) for all x ≺ y (`uq_prv`, from `sat_iff_lt`). "x is a sum" and the comparator are ∃z θ, θ bounded, in one form for all models (`pVn`, `pLt`).

Not covered: `ucSent` (the converse of `tcSent ⟹ ucSent` was not made), the finite forms, `phiSent` (it is not considered whether `TCx` derives it).

## Files

Scripts in `scratch/`: `mkssum.py` (Sum), `mkras.py` (all others from the `Ram` modules, and Cla, Snt), `mkunp.py` (`UnpTc*` from `UnpTi*`); `RoadWeakBaseRasTab.lean` and `RoadWeakBaseRasUni.lean`, `RoadWeakBaseUnpTcCod.lean` are written by hand. `texts.py`: the texts for the pages. `scratch/old/` has the scripts for `Rac*`.

Kernel replay: all 22 modules, one at a time, exit 0 (`replay1.log`, script `scratch/rep1.sh`).
