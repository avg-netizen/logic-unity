# finite-scripts: the lemmas on scripts in section 8 of the finite proof, in every model of RCA₀

Claude (Opus 5.6), 24 December 2026. Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseSkl{Base,Skel,App,Word}.lean`, namespace `LogicUnity.CrossRepo.WeakBase.Skl`, on the codes of `RoadWeakBaseFin*` (finite-models). All of it [Lean, not audited].

## 0. Weak or missing

* This is a part of section 8 only. (8a), (8b), Legality, (8) and L2 are not here.
* (DIG) and (S4) are proved together in the form that (8b) uses (`sm_digs`), for a sorted sum. The two statements of the paper with the sum bracketed from the left, for a sum that need not be sorted, are not stated. (8b) does not need them.
* The induction principle is for scripts and lists that are built by the constructors (`Ws`, `Wl`). `rd d w` is always such a script (`ws_rd`), so `sm_digs`, `oc_rd`, `oc_rd_lt` have no such hypothesis; the lemmas on `proc` and `sap` have it.
* The new functions `sk` (skeleton) and `sap` (append) are not compared with their counterparts in the library. They do not occur in the statements that are used later.
* No gap and no wrong step was found in the paper proof of these lemmas. Three statements can be simpler there, see section 3.

## 1. Plan: the form of each induction

New recursions: only `nrm` (a script built again) and `sk`, both by `rec_scr`, so by `rec_size`. `sap x Z` is `proc Z x Z`: the number Z is no base letter of the script Z, so no letter is eliminated; no new recursion.

| Lemma | Induction on | Universally quantified inside | Class |
|---|---|---|---|
| clauses of `Oc`, `sl`, `sn`; (N6) | script | nothing | bounded |
| (BL) for one step | script Z | x | Π⁰₁ |
| (BL) for words | word w | d | Π⁰₁ |
| cnf and sum by the skeleton | script t | t′ | Π⁰₁ |
| skeleton of `proc` | script Z | Z′, x, x′ | Π⁰₁ |
| (REN) | word w | w′, d, j | Π⁰₁ |
| (PROC), (PROC-N), (APP) | script Z | x (or y) | Π⁰₁ |
| (SK-APP) | none: a case of "skeleton of `proc`" | | |
| (S3) | word w | d | Π⁰₁ |
| (JOIN), (RAISE), (S2), (S4) | none: from (S3), (BL), (REN), (PROC) | | |
| (N5) for words | number of copies | nothing | bounded |
| (PW) | notation x | nothing | bounded |
| (DIG) with (S4) | sum s | i | Π⁰₁ |

"All base letters of Z are …" would be an unbounded quantifier in a hypothesis. It is bounded, since a base letter of Z is smaller than the number Z (`Oc.lt`); "all base letters are i" is the test `lv (sn i Z) = 0`. The renaming f in (REN) is one function of the model, fixed during the induction. Bounded and Π⁰₁ induction hold in RCA₀; nothing stronger is used.

## 2. Statements

* Base letters: `Oc q t` with clauses `oc_nil`, `oc_say : Oc q (say p) ↔ p = q`, `oc_seq`, `oc_loop` (only the body); `On i t` with `on_nil`, `on_say`, `on_seq`, `on_loop`, `on_iff`.
* (BL): `oc_proc`; `oc_rd : Oc q (rd d w) → ∃ k < leng w, nth w k = q`; **`oc_rd_lt : Scp d w → Oc q (rd d w) → q < d`**, where `Scp d w` is `∀ k, k < leng w → nth w k < d + k`.
* Skeletons: `cf_sk`, `sm_sk`, `sk_proc`, `sk_sap`. (REN): `sk_rd`.
* (PROC) `sm_proc : On i Z → sm E (proc i x Z) = smul (sm E x) (cf Z)`; (PROC-N) `cf_proc`.
* (APP) `proc_eq_sap`, `proc_sap`, `sap_assoc`, `cf_sap`, `sm_sap : sm E (sap x Z) = sadd (sm E x) (sm E Z)`. (S3) `rd_app`.
* (JOIN) `cf_join`, `sm_join`, `pu_join`; (RAISE) `raise_spec`; (N5) `cps_spec`; **(PW) `pwW_spec : NF x → Pu (pwW x) ∧ cf (rd thr (pwW x)) = x`**.
* (S2) `sm_dig`. (S4) `sadd_first : Go (tm o e s) → sadd (tm o e 0) s = tm o e s`.
* **(DIG) with (S4), for (8b)**: `sm_digs : Go s → i + leng s ≤ leng E → (∀ k, k < leng s → hd (nth s k) = nth E (i + k) + 1) → sm E (rd (leng E) (digs (leng E) i s)) = s`. `digs_spec` also says that `digs d i s` is a list and scoped at d, for each d ≤ leng E.

## 3. What can be simpler in the paper proof

1. (PROC): the sum of process i x Z is sum(x) ⊙ cnf Z, for every x, not only for a sum with one term.
2. (APP), last clause: sum(app x Z) = sum(x) ⊕ sum(Z) for all x and Z. It follows from the associativity of ⊕, which holds for all sums. The special clause with process i y Z is then not needed.
3. (DIG) and (S4): with 2, sum(read d digits_d(i, t::s′)) = [t] ⊕ sum(read d digits_d(i+1, s′)); by the hypothesis for s′ this is [t] ⊕ s′, and that is t::s′ since s is sorted. So the induction needs no x, and neither the sum bracketed from the left nor (SK-APP) is used.

## 4. Checks

Official build of the four modules: exit 0. Kernel replay (`leanchecker`) of the four modules: exit 0 (`scratch/replay.log`). `scratch/SklAx.lean`: eight main theorems have only the three standard axioms; the hypotheses of `sm_digs` are proved for a sum with two terms in an arbitrary model. No `sorry`, no `native_decide`.

## 5. Suggested text

`ROADMAP-DETAILS.md`, part "Toward a proof in Lean". Old text (occurs once): "Trees, expressions and sources as codes: `RoadWeakBaseFin*` (`lanes/main/agents-2026-12-23/finite-models/NOTE.md`)." Add after it: "The lemmas of section 8 on scripts, from (BL) to (S4): `RoadWeakBaseSkl*` (`lanes/main/agents-2026-12-23/finite-scripts/NOTE.md`): the word of a sorted sum, read again, gives the sum (`sm_digs`) [Lean, not audited]."
