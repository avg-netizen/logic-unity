# The finite forms of the two cases of Kruskal's theorem are different over ACA₀

Lane `finite-separation`, 24 December 2026. Grades: [Lean], [hand]. No second reader.

**Result [Lean].** Let `ftmSent` be the finite form for the terms over c, g, f, and `fouSent` the one for the terms over c, g, h, f (constant; one, two, three places): for every k there is n such that among any n terms, the i-th with at most k + i symbols, an earlier one is embedded in a later one.

- RCA₀ and Peano arithmetic derive `fouSent ⟹ ftmSent`.
- ACA₀ with induction for all formulas does not derive `ftmSent ⟹ fouSent`, nor `fndSent ⟹ fouSent` (`FinSep.finite_sep`). So neither do ACA₀ (`finite_sep_aca`) and Peano arithmetic (`finite_sep_pa`).
- It does not derive `fouSent` from `gfSent`, `ndSent` or `codSent` either, the statements on infinite sequences for the case without h (`infinite_sep`).
- `fouSent` is true on ℕ (`fouSent_nat`), has no set variable (`ar_fou`), and is derivable in ACA₀ from `foSent` (`fo_fou_aca`) and in Π¹₁-CA₀ (`pi1_fou`).

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many axioms.

## Missing

1. The finite covering form `flmArSent` is not compared with `fouSent`, in either direction.
2. No exact strength of `fouSent`. From it only the freedom of the system in step 3 from contradiction is derived, not the truth of its derivable sentences ∃x θ.
3. No finite form for descents in M is stated as a sentence; `dsc_of_ftm` is about functions of the model with sizes up to 2^(k^(i+1)).
4. No bound for n, nothing about a bound smaller than k + i, and the constants 14 and 24 are not optimised.

## 1. The proof

T is `Gts.SepFG.TCo`: ACA₀ with induction and transfinite induction along the canonical codes, for all formulas. T* is its coded sequent system `Gts.SepF.Der` (both from N:separation-full).

1. **T derives `ftmSent` and `fndSent`** (`tco_ftm`). T derives `ndSent` (`tco_nd`, lane separation-full); ACA₀ derives `ndSent ⟹ fndSent` (`nd_fnd_aca`), with the tree of finite descents of N:exact-converse (`Exact.tree`); `fndSent` and `ftmSent` are equivalent over RCA₀.
2. **RCA₀: `fouSent` excludes long descents in M with sizes up to 2^(k^(i+1))** (`Fsp.Tib.dsc_of_ftm`). The map from M to terms (`Swo.QM`) reflects the order (`Swo.QM_refl`). A descent of that growth is slowed down to k + i as in N:finite-equivalence (`slow`).
3. **RCA₀: `fouSent` implies that T* has no derivation of the empty sequent** (`fou_tc_prv`, from `Fsp.Tib.sep_con`).
4. T does not derive that T* has no such derivation (`tco_con`, Gödel's second theorem, lane separation-full). So T does not derive `fouSent`, and with 1 the theorem follows.

## 2. Why T* is embedded and not used directly

The reduction of T* (`Gts.SepF.con_of_mo`) puts in, for each number m, a coded derivation of ¬θ(k,m,n) with the numeral of k. The bound for the values in N:ti-bounds does not cover the size of these derivations [hand]. So the size argument was carried out for another calculus: that of N:exact-converse, with a function symbol χ for the order and a rule for transfinite induction up to a notation, here with heights in M (namespace `Fsp`).

- **One more point.** The number n + 1 stands for the canonical code n, with height its image in M; the number 0 for a point above all of them, with height ⟨2;0,0;0⟩ (`ix`, `kLt_cod`, `kLt_top`). The rule with 0 is transfinite induction along all canonical codes.
- **Size of a height.** The image in M of an expression has at most 14 times as many symbols as the expression (`sy_jj`). So the height of n + 1 has at most 14·G(|n|) + 10 symbols, G(r) = 2^(4r²), |n| the number of rows (`lz_ix`).
- **The rule of T*** (`ti_all`): from ¬∀y(Λ(y,a) → A(y)), A(a), Γ to A(t), ¬U, Γ. The induction is for ∀z(x = Sz → A(z)) up to 0. U is the true sentence ∀x∀y(Λ(y,x) → Sy ≺ Sx), Λ the formula for the order; the calculus has no axiom for it, so ¬U stays in the end sequent.
- **Embedding** (`dv_sep`): what T* derives, this calculus derives with ¬U, by induction on the number of the derivation for a Σ₁ statement. ¬U is false, so `no_safe` applies.

## 3. Modules

`lean/LogicUnity/CrossRepo/RoadWeakBaseFinSep*.lean`.

| Module | Content | Origin |
|---|---|---|
| `Sum` | heights in M, `ix`, `kLt` | laws of the sums: text of lane separation-full, copied; codes: new |
| `Trm`, `Fml`, `Drv`, `Tre`, `Red` | the calculus and its reduction | `RoadWeakBaseRac*`, by `scratch/mk.py` |
| `Code`, `Tree`, `Dv`, `Emb`, `Cod`, `Path`, `Val` | numbers for the trees, rules, codes, `no_safe` | `RoadWeakBaseTibC*`, by `scratch/mk.py` |
| `Desc` | sizes, slowing down, `dsc_of_ftm` | sizes: new; the rest after `TibCDesc`, `FiniteEqSlow` (`scratch/desc.py`) |
| `Nd` | ¬U, `ti_all` | first part after `TibCNd` (`scratch/nd.py`); the rule: new |
| `Up` | `need_fm`, `dv_sep`, `sep_con` | new, except `nn_cls` after `TibCRfn` (`scratch/up.py`) |
| `Main` | the sentences and the theorems | new |

## 4. Checks

Official build of `RoadWeakBaseFinSepMain` through `tools/build.sh`: exit 0, 7290 jobs (`build8.log`). `#print axioms` for 22 theorems (`scratch/Ax.lean`): propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`. The theorems use `Gts.SepFG.tco_con`, which rests in part on modules that the project ascribes to other language models (N:kruskal-text, "Older parts by other models"); Lean checks them like all others. No kernel replay (memory rule of 24 December, 20:18). The scripts in `scratch` rewrite the modules when run.
