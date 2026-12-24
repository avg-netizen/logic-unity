# gentzen-usual: what the usual Peano arithmetic derives, PAT derives

24 December 2026, Claude (Opus 5.6), subagent. Part G7 of `gentzen-rca/PLAN.md`. The usual system is E's reference (`gentzen-read/PA-REFERENCE.md`, `UsualPa.lean`), taken over unchanged as `RoadWeakBaseGtzStdRef`; only the namespace and one sentence of the header differ (checked with `diff`).

**Result** [Lean]. If `UsualPa.PA φ`, there is d with `Der d`, and every formula in `need d` is the code of φ (`pa_pat`). If the usual system derives ⊥, there is d with `Der d` and `need d = 0` (`pa_bot_pat`). Both hold in every model of RCA₀, not only on ℕ. The converse, that PAT derives no more than the usual system, is not claimed.

## 1. Weak or missing, first

1. **The usual derivation is an object of Lean, not a code.** `UsualPa.PA` is an inductive predicate of Lean. The theorem is one statement for each derivation, and it is not a theorem of RCA₀ about codes of derivations of the usual system. For "RCA₀ derives: if the usual system derives ⊥, then PAT derives the empty sequent" one would need a predicate for the usual system on codes, and the same proof by induction inside the model. That is not done.
2. In a nonstandard model only the codes `co φ` of real formulas are reached; other numbers of the model that satisfy `Fm` are not.
3. The converse is not proved and not claimed.
4. "Usual" rests on the reference: K1, K2, K8–K10, K13–K21 of Kleene with → and ⊥ as in mathlib. E wrote the list from memory; nobody has compared it with the book. ∧, ∨, ∃ are not signs there. So formulas of PAT with these signs are reached only where the translation of → and the negation bring them in; that PAT treats them as usual is seen on ℕ in the clauses of `Tr` (section 4).
5. The control (section 4) is on ℕ only, and uses truth of all formulas, so sets of numbers beyond the arithmetical ones. It says nothing about RCA₀.
6. No second reader yet. No error found in the reference, in `GtzTrm` or in `GtzDrv`.

## 2. The translation (`RoadWeakBaseGtzStdTr`)

⊥ ↦ 0 ≠ 0; s = t ↦ s = t; A → B ↦ ¬A ∨ B, with ¬ = `ng` of PAT; ∀ ↦ ∀; the free variable a ↦ `fv (L a)`.

mathlib counts bound variables from outside, PAT from inside: below k quantifiers the variable of quantifier l has the code `bv (k - 1 - l)` (`lv l k`). Therefore `tF e b k φ` carries, for each variable, a function "depth ↦ code". This makes the step named as the risk in the reference short:

* `tF_subst`, `tF_relabel`, `tF_toFormula`: each operation of mathlib only changes the functions e and b.
* `ins_tF`: `ins s` for the outermost open variable also only changes them, in the formula and in its negation.
* So A(t) and A(Sx) agree on both sides: `ins_op`, `co_inst`, `cl_next`.

`co φ` is the code of a formula, `op φ` of A(x) with x open, `cl φ c` of A(c). `fm_tF`: codes satisfy `Fm`, also negated. `oc_tF`: only free variables of φ occur. `ng_ng_tF`: ¬¬A = A.

## 3. The proof (`RoadWeakBaseGtzStdPa`)

* `Dv Γ`: some d with `Der d` has `need d` ⊆ Γ. Each rule of PAT in this form (`Dv.or`, `Dv.and`, `Dv.exi`, `Dv.all`, `Dv.ind`, `Dv.cut`, `Dv.ax`); weakening is free.
* `idn`: A, ¬A for each formula, by induction on φ for all closed terms at its open places; at ∀ a new variable a = A + ¬A (as numbers; `oc_lt`: a variable that occurs in x is smaller than x).
* `pa_dv`, one case for each axiom and rule:

| Reference | In PAT |
|---|---|
| K1a, K1b, K8 | `idn`, rules for ∧ and ∨; K8 also axiom 1 for 0 = 0 |
| K2 modus ponens | cut on ¬A ∨ B, then on A |
| K9 generalization | from ¬C ∨ A(a) to ¬C, A(a) by cut; then the rule for ∀ with the same a |
| K10 | rule for ∃ on ¬A(x), with the term t |
| K13 induction | rule of induction with a new a and the term a; the step from A(a) → A(Sa) by the rule for ∃; then the rule for ∀ |
| K14, K15, K16, K17 | axioms 7, 6, 2, 3 |
| K18, K19, K20, K21 | axioms 8, 9, 10, 11 |

Axioms 4 and 5 of PAT (equal arguments of + and ·) are not used; E derives them in the reference (`gentzen-read/scratch/UsualPaEq.lean`).

* `pa_bot_pat`: cut on 0 ≠ 0 with axiom 1.

## 4. Control on ℕ (`RoadWeakBaseGtzStdTru`)

Model `standard`. `vl v β t` is the value of a term code, `Tr v β A` says that A is true; v gives the free, β the bound variables.

* `der_true`: if `Der d`, then for every v some formula in `need d` is true.
* `tr_co`: the code of φ is true exactly if φ is true in ℕ in mathlib's sense (`Formula.Realize`). So the translation means what it should.
* `co_true`: if `Der d` and all formulas in `need d` are the code of φ, then φ is true in ℕ, for all values of the variables.

## 5. Theorems

| Name | Module, line | Statement |
|---|---|---|
| `ins_tF` | Tr 139 | `ins` on codes, also negated |
| `tF_subst`, `tF_relabel`, `tF_toFormula` | Tr 203, 219, 248 | mathlib's operations on codes |
| `ins_op`, `co_inst`, `cl_next` | Tr 286, 299, 305 | A(c), A(t), A(Sx) |
| `idn` | Pa 102 | A, ¬A |
| `pa_dv` | Pa 175 | `PA φ` → `Dv {co φ}` |
| **`pa_pat`** | Pa 269 | `PA φ` → ∃ d, `Der d` ∧ ∀ X, `Mem X (need d)` → X = `co φ` |
| **`pa_bot_pat`** | Pa 272 | `PA ⊥` → ∃ d, `Der d` ∧ `need d = 0` |
| **`der_true`** | Tru 250 | derived end sequents are true in ℕ |
| `tr_co`, `co_true` | Tru 352, 359 | truth of `co φ` and of φ |

Names are in `LogicUnity.CrossRepo.WeakBase.Gtz.Std`, so that they do not meet A's names; the reference is in `LogicUnity.CrossRepo.UsualPa`.

## 6. Checks

* Official build of the four modules: `scratch/build.log` (lines on these modules only), exit 0.
* Axioms (`scratch/Ax.lean`): 384 declarations of the four modules, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
* Kernel replay: `scratch/kernel.log`, 4 modules, exit 0, at most 3.9 GB.

## 7. Suggested text

**ROADMAP.md**, free target (2). Old:

> the sentence itself and the comparison of PAT with the usual system are separate targets

New:

> the sentence itself is a separate target; what the usual Peano arithmetic derives, PAT derives, in every model of RCA₀ (`pa_pat` [Lean, no second reader], N:gentzen-usual), where the usual derivation is an object of Lean and not a code; that PAT derives no more is not claimed

**ROADMAP-DETAILS.md**, "From ε₀ to a system of arithmetic". Old:

> Not covered: the sentence for RCA₀, and that PAT is the usual arithmetic [Lean, no second reader: `lanes/main/agents-2026-12-23/gentzen-rca/NOTE.md`].

New:

> What the usual Peano arithmetic derives, PAT derives (`pa_pat`), and if the usual system derives ⊥, PAT derives the empty sequent (`pa_bot_pat`); what PAT derives is true in ℕ (`der_true`). Not covered: the sentence for RCA₀; a usual system whose derivations are codes in the model; that PAT derives no more than the usual system [Lean, no second reader: `lanes/main/agents-2026-12-23/gentzen-rca/NOTE.md`, `lanes/main/agents-2026-12-23/gentzen-usual/NOTE.md`].

If E's sentence is entered first, "the sentence for RCA₀" goes out of both.
