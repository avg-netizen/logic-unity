# ti-codes: transfinite induction along each canonical code

RCA₀ derives: if no sequence of canonical codes descends (`ndSent`), then second-order arithmetic with comprehension for formulas without quantifiers over sets, induction for all formulas, and transfinite induction for all formulas up to each fixed sum N of the comparator derives no contradiction. The canonical codes embed in these sums, and the sums in the codes, with the same order.

## Missing

- **N is a sum of the comparator, not a code string.** In every model of RCA₀ each canonical code c is such a sum (`cx c`), each sum x has a canonical code (`codT x`), and both maps keep the order in both directions (`cx_lt`, `cLt_sh`) [Lean]. That the system itself derives transfinite induction along the strings below c from that along the sums below `cx c` is only [hand]: it needs the maps and these two facts inside the system.
- **That each true instance m ≺ n, or ¬ m ≺ n, for constants is derivable in S + TI from the clauses is only [hand]** (Section 2). In Lean: a function of a model of RCA₀ that satisfies the clauses has the value 1 exactly for m ≺ n (`sat_iff_lt`, `sat_unique`).
- That arithmetic can define χ and prove the clauses is not shown. So the step to a system without the symbol χ, such as T of N:finite-strength, ACA₀ + {"the codes below c are a well-order" : c a canonical code}, is not made here.
- **Sharpness is not shown here.** N:finite-strength says by hand, with sources, that T is the system that belongs to the finite forms. That S + TI along the sums does not derive `ndSent`, and that it derives the well-order below each code, would be the work of `godel-ti` for the modules `RoadWeakBaseRas*`; it is not done.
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
- `RoadWeakBaseRasCla`: **`cla`** has for each expression in the bodies one to three clauses with variables ("the value of S e is the value of e, plus 1"; a call is the value of the body at the argument), and six more: x ≺ y is the value 1 of the function number 11, congruence of χ, ≺ is irreflexive and transitive. `VK K` is these and "the constant n + 1 is S of the constant n" for n < K. **`sat_chi`, `val_VK`**: all are valid.
- `RoadWeakBaseRasUni`: **`sat_iff_lt`, `sat_unique`**: a function E of the model that satisfies `cla` has E x y = 1 exactly where χ has, and E x y = χ(x, y) for all y ≠ 0. At y = 0 this is stated only for the entries of the function number 11 (`rt_all`).

*Closed instances* [hand]: for constants m, n the proof of `sat_iff_lt` uses finitely many instances of the clauses with constants; each comes from its clause by ∀ and cut, and the terms in it are computed with the axioms for S, +, · and the constants below K.

## 3. The heights [Lean]

`RoadWeakBaseRasSum`: natural sum of the sums of the comparator (`vs`), and one atom in place of ω^(a+1) (`vw`) and of ε_(a+1) (`ve`), with the laws that the reduction needs. The type is not left: the operations go from sums to sums, so no bound c′ is needed. **`no_desc`**: a descent of sums gives a descent of canonical codes. Then `Trm, Fml, Drv, Tre, Red` are made by script from the modules `Ram`.

## 4. The sentences [Lean]

- **`nd_tc_prv`**, `gf_tc_prv` (`RoadWeakBaseRasSnt`): RCA₀ derives `ndSent ⟹ tcSent` and `gfSent ⟹ tcSent`; `tcSent`: for all K, S + TI has no derivation of the empty sequent from `VK K` (`tru_tcSent`).
- **`nd_uc_prv`**, `gf_uc_prv`, `tc_uc_prv` (`RoadWeakBaseRasHilSen`): the same for the usual system, a Hilbert calculus without set terms, with comprehension and transfinite induction as axioms (`ucSent`, `tru_ucSent`). `ucSent_nat`: `ucSent` and `tcSent` are true on ℕ.
- `hder_cx`: for each canonical code c, transfinite induction up to `cx c` is an axiom, for each formula A(x). Controls: `comp_prv`, `ti1_prv`, `comp_not`.

## Files

Scripts in `scratch/`: `mkssum.py` (Sum), `mkras.py` (all others from the `Ram` modules, and Cla, Snt); `RoadWeakBaseRasTab.lean` and `RoadWeakBaseRasUni.lean` are written by hand. `scratch/old/` has the scripts for `Rac*`.
