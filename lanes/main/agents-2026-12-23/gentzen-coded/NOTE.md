# gentzen-coded: the usual Peano arithmetic as a system on codes, in every model of RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Plan: `PLAN.md` (41933c6). It closes the gap named first in `gentzen-usual/NOTE.md`, section 1.

**Result** [Lean]. In every model of RCA₀: if `HDer d` (d is a coded derivation of the usual system) with the formula `fml d`, there is e with `Der e`, and every formula in `need e` is the translation of `fml d` (`hder_der`). RCA₀ derives `epsSent ⟹ paSent`, `ndSent ⟹ paSent` and `patSent ⟹ paSent` (`eps_pa_prv`, `nd_pa_prv`, `pat_pa_prv`); `paSent` says that there is no d with `HDer d` and `fml d` = ⊥ (`tru_paSent`). On ℕ, `UsualPa.PA φ` holds if and only if the code of φ has a derivation `HDer` (`pa_iff`). No step failed in RCA₀.

## 1. Weak or missing, first

1. **The list of axioms is still from memory.** `HDer` has the rules of `UsualPa.PA`, and `pa_iff` ties the two together on ℕ. Whether `UsualPa.PA` is Kleene's list has not been checked with the book.
2. `pa_iff` is for ℕ. In every model only one direction is proved (`pa_hder`: what `UsualPa.PA` derives has a derivation `HDer`). In a model with nonstandard numbers `HDer` also speaks about codes that are not codes of formulas of Lean; that is intended.
3. The converses are not proved and not claimed: that PAT derives no more than the usual system, and the three implications backwards.
4. What `paSent` says is known through `tru_paSent`, that is, through its truth in the models of RCA₀, as for E's `patSent`. The formula itself was not written out by hand. It is not shown here that `paSent` is equivalent to a sentence without set variables (for `patSent` there is `pat_ar_prv`).
5. A derivation is not unique: an axiom node has three places for data, and places that an axiom does not use may hold anything (1a, 8, 10, 13), or any term without open places (14 to 21, where the condition asks for three terms). This changes nothing in what is derived.
6. `fml d` is defined for every number d; it means something only if `HDer d`. Then it is a formula (`hder_hf`).
7. No second reader yet. No error found in `GtzStd*`, `GtzTrm`, `GtzDrv`, `GtzSen`.
8. Correction to `PLAN.md`: 1240 lines, not 970; the module on ℕ has 408 lines instead of 220, because the comparison of A(t) and A(Sx) goes through the translation (section 5).

## 2. The system (`RoadWeakBaseGtzHilFm`, `RoadWeakBaseGtzHilDrv`)

**Formulas.** Codes of their own: `Fa` for ⊥, `Im A B` for A → B; s = t and ∀ as in PAT. `Hf k A`: A is a usual formula with open places below k; one "iff" lemma for each sign. `Im` is the node with the label that PAT uses for ∨, and `Fa` is the node 0 ≠ 0. Reason for own codes: with A → B written as ¬A ∨ B the clause for → would hold only for formulas, and PAT has formulas (∧, ∨, ∃, s ≠ t) that are no translations. Reason for these labels: `ins` and `Oc` of `GtzTrm` only look at the kind of a label, so they can be used unchanged.

**Derivations.** Three kinds of nodes:

| Node | Rule | Condition |
|---|---|---|
| `hAx i a b c` | axiom number i, formula `axf i a b c` | `axc i a b c` |
| `hMp A B d e` | 2: from A and A → B to B | `HDer d`, `fml d` = A, `HDer e`, `fml e` = A → B, A and B formulas |
| `hGen C A a d` | 9: from C → A(a) to C → ∀xA(x) | `HDer d`, `fml d` = C → A(a), a not free in C or A |

The numbers i = 0, …, 12 are 1a, 1b, 8, 10, 13, 14, …, 21. Induction (13) is for every A(x) with `Hf 1 A`, other free variables allowed, and A(Sx) is `nxt 0 A`. `hder_ax`, `hder_mp`, `hder_gen` say what `HDer` means at a node, `hder_k1a` to `hder_k21` give each axiom with its condition and its formula, and `hder_cases` says that there are no other nodes. `HDer` is a relation of the model by recursion on d (`rel_ex`), as `Der` is.

## 3. From the usual system to PAT, inside the model

* `tr`: ⊥ ↦ 0 ≠ 0, A → B ↦ ¬A ∨ B, the rest unchanged; a function of the model. It gives formulas of PAT (`fm_tr`), commutes with `ins` (`tr_ins`), and keeps the free variables (`oc_tr`).
* **Which induction.** The statement for d is "if `HDer d`, there is e with …", where … is bounded: Σ⁰₁ induction, with Σ⁰₁ collection for the strong form (`ex_ind`). No function d ↦ e is defined.
* **The one step that needed care: A, ¬A for a coded formula** (`idn_fm`). By induction on A one needs F(a) at ∀xF; its code may be larger than that of ∀xF, and "for all a there is e" is not Σ⁰₁. Instead `opn q k F` puts free variables at all open places at once, and the induction is on F itself with q as a bounded parameter. So `idn_fm` holds for every A with `Fm 0 A`, nonstandard ones included; `gentzen-usual` had it for formulas of Lean only.
* The axioms one by one: `ax_dv`, with the same derivations in PAT as in `gentzen-usual`, section 3. Modus ponens: cut on ¬A ∨ B, then on A. Generalization: cut, then the rule for ∀ with the same a.
* `hder_bot`: if `fml d` = ⊥, a cut with axiom 1 for 0 = 0 gives e with `Der e` and `need e` = 0.

## 4. The sentences (`RoadWeakBaseGtzHilSen`)

E's construction: a formula with its meaning in every model (`dHf`, `dnxt`, `dfml`, `dHDer`), then `paSent`. Controls: `paSent_nat` (true on ℕ), and `k18_prv`: with the same formula for `HDer`, RCA₀ derives that 0 + 0 = 0 has a derivation. So the formula is not empty.

## 5. On ℕ (`RoadWeakBaseGtzHilStd`)

* `rc φ` is the code of φ, `ro φ` that of A(x). `tr` maps them to the codes `co φ`, `op φ` of `gentzen-usual`, and different usual codes have different translations (`tr_inj`). So `rc_inst` (A(t)) follows from `co_inst`, and `ro_next` (A(Sx)) in the same way.
* `pa_hder`: from `PA φ` to `HDer`, one case for each rule, in every model.
* `rF_surj`, `rF_inj`: on ℕ every usual code is the code of a formula, and of one only.
* `hder_pa`: back to `PA φ`, by induction on d, one case for each rule. For generalization it is needed that a free variable of φ occurs in its code (`oc_rF`).

## 6. Theorems

| Name | Module, line | Statement |
|---|---|---|
| **`hf_iff`**, `hf_im`, `hf_al` | Fm 108, 114, 115 | usual formulas, sign by sign |
| `ins_nxt` | Fm 162 | c put into A(Sx) is Sc put into A(x) |
| `fm_tr`, `oc_tr`, `tr_ins` | Fm 215, 218, 232 | the translation: formulas of PAT, same free variables, commutes with `ins` |
| `ex_ind` | Idn 21 | induction for "there is e" with a bounded parameter |
| **`idn_fm`** | Idn 144 | `Fm 0 A` → PAT derives A, ¬A |
| `HDer`, `hder_iff` | Drv 84, 86 | the predicate and its clause |
| `hder_ax`, `hder_mp`, `hder_gen` | Drv 91, 92, 93 | one "iff" for each kind of node |
| `hder_k1a` … `hder_k21` | Drv 100, 124 | the axioms one by one |
| `hder_cases` | Drv 95 | there are no other nodes |
| `hder_hf` | Drv 128 | what is derived is a formula |
| `ax_dv` | Drv 250 | PAT derives each axiom, translated |
| **`hder_der`** | Drv 312 | `HDer d` → ∃ e, `Der e` ∧ ∀ X, `Mem X (need e)` → X = `tr (fml d)` |
| `hder_bot` | Drv 314 | `HDer d`, `fml d = Fa` → ∃ e, `Der e` ∧ `need e = 0` |
| `paSent`, **`tru_paSent`** | Sen 54, 56 | `Tru 𝔐 paSent` ↔ ¬∃ d, `HDer d` ∧ `fml d = Fa` |
| **`pat_pa_prv`, `eps_pa_prv`, `nd_pa_prv`** | Sen 59, 61, 63 | the three implications, derived in RCA₀ |
| `paSent_nat`, `k18_prv` | Sen 65, 74 | controls |
| `tr_inj` | Std 75 | different usual codes, different translations |
| `rc_inst`, `ro_next` | Std 130, 162 | A(t), A(Sx) |
| `pa_hder` | Std 177 | `PA φ` → ∃ d, `HDer d` ∧ `fml d = rc φ`, in every model |
| `rF_inj`, `rF_surj` | Std 240, 284 | codes and formulas on ℕ |
| `hder_pa` | Std 348 | back to `PA φ`, on ℕ |
| **`pa_iff`** | Std 407 | both directions, on ℕ |

Names are in `LogicUnity.CrossRepo.WeakBase.Gtz.Hil`, modules `RoadWeakBaseGtzHil…`.

## 7. Checks

* Official build of the five modules: `scratch/build.log` (lines on these modules only), exit 0.
* Axioms (`scratch/Ax.lean`, `Ax.log`): 309 declarations of the five modules, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
* Kernel replay: `scratch/kernel.log`, 5 modules, exit 0, at most 3959 MB.
* No existing module was changed.

## 8. Suggested text

Each old text occurs exactly once in its file (checked by script, `scratch/quotes.py`).

**ROADMAP.md**, free target (2). Old:

> what the usual Peano arithmetic derives, PAT derives (`pa_pat`), where the usual derivation is an object of Lean and not a code; that PAT derives no more is not claimed

New:

> what the usual Peano arithmetic derives, PAT derives, for derivations of Lean (`pa_pat`) and for coded derivations in every model of RCA₀ (`hder_der`); so RCA₀ derives that, if no sequence of canonical codes descends, the usual system does not derive ⊥ (`nd_pa_prv` [Lean, no second reader], N:gentzen-coded); that PAT derives no more is not claimed

**ROADMAP-DETAILS.md**, "From ε₀ to a system of arithmetic". Old:

> Not covered: a usual system whose derivations are codes in the model; that PAT derives no more than the usual system;

New:

> The usual system is also defined on codes in every model (`HDer`, formula `fml`; on ℕ it derives the code of φ if and only if `UsualPa.PA φ`, `pa_iff`); what it derives there, PAT derives (`hder_der`), and RCA₀ derives `epsSent ⟹ paSent` and `ndSent ⟹ paSent` (`eps_pa_prv`, `nd_pa_prv`; what `paSent` says, that no coded derivation of the usual system ends with ⊥: `tru_paSent`; no second reader: `lanes/main/agents-2026-12-23/gentzen-coded/NOTE.md`). Not covered: that PAT derives no more than the usual system;

**lanes/main/weak-base/EXPOSITION.md**, table. Old:

> | What the usual Peano arithmetic derives, PAT derives | `Std.pa_pat` | no | `gentzen-page` |

New (two rows added):

> | What the usual Peano arithmetic derives, PAT derives | `Std.pa_pat` | no | `gentzen-page` |
> | The same for coded derivations, in every model of RCA₀ | `Hil.hder_der` | no | none |
> | If no sequence of Cantor normal forms below ε₀ descends, the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv` | none |

**lanes/main/weak-base/EXPOSITION.md**, "Is PAT the usual arithmetic?". Old:

> Two limits: this theorem is about derivations of the usual system as objects of Lean, so it is not a sentence that RCA₀ derives, and in a model with nonstandard numbers it says nothing about derivations of nonstandard length in the usual system. And it is not claimed that PAT derives no more than the usual system.

New:

> This theorem is about derivations of the usual system as objects of Lean. The usual system can also be defined on codes, in every model of RCA₀ [`Hil.HDer`]; on the usual numbers it derives the code of φ if and only if the usual system derives φ [`Hil.pa_iff`]. What a coded derivation derives, PAT derives, inside the model and also for derivations of nonstandard length [`Hil.hder_der`]. So RCA₀ derives: if no sequence of Cantor normal forms below ε₀ descends, no coded derivation of the usual system ends with ⊥ [`Hil.eps_pa_prv`]. It is not claimed that PAT derives no more than the usual system.
