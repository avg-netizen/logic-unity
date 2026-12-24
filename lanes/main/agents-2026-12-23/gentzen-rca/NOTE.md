# gentzen-rca: from a derivation of the empty sequent in PAT to a descending sequence below ε₀, in every model of RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Plan and paper proof: `PLAN.md`. This note covers G1 to G5; the sentences (G6) are written by E, the comparison with the usual system on ℕ (G7) by B.

**Result** [Lean], `pat_of_eps` in `RoadWeakBaseGtzRed`. In every model of RCA₀: if no sequence of notations below ε₀ descends, there is no d with `Der d` and `need d = 0`, that is, no derivation of the system PAT with the empty end sequent. The hypothesis is word for word the right side of `tru_epsSent`.

## Weak or missing

1. **It is a theorem about all models, not yet a sentence that RCA₀ derives.** That step is G6: E's module `RoadWeakBaseGtzSen` (`patSent`, `eps_pat_prv`, `nd_pat_prv`) uses `pat_of_eps`. It was in the working tree and not yet committed when this note was written; I have not checked it.
2. **PAT is the system as written in `RoadWeakBaseGtzDrv`.** That it is the usual arithmetic is not proved here (G7). Until then the pages say only "the system PAT".
3. **`Tre`, `Red` and `Ctl` have no second reader.** `Trm`, `Sum` and `Drv` were read by E (`gentzen-read/NOTE.md`), without an error in `Der` or `need`.
4. Only the implication is proved. Nothing is said on whether the hypothesis is needed, on a converse, or on what RCA₀ derives alone.
5. In a model with nonstandard numbers d ranges over all numbers of the model, so also over derivations of nonstandard size, with nonstandard formulas. "Sequence" means a function that is a set of the model.
6. The functions are chosen from existence theorems; each is a function of the model with a Σ⁰₁ graph (`fn_…`), and its clauses are proved. They are not programs that Lean can run. The tests on numbers were made with the Python programs, not with the Lean definitions.

## How the proof goes

* *Closed trees* (`Gd`): a derivation d of PAT with numbers ρ for its free variables (`sL d ρ`); "lower the cut rank by one" (`sR T`); a cut on an evaluated formula (`sK C T U`). No substitution into derivations is needed.
* *End sequent* (`In T X`): at a leaf the values of the formulas in `need d`, without the false closed literals. So a true literal that is cut needs no work: its negation is in no end sequent (`in_nfls`).
* *Last rule* (`hdr`) and *premise number m* (`ch m T`), by recursion on T. An induction becomes n cuts (`chn_spec`). `sR` turns a cut on C into a cut of two trees `sR`, and its rank bound falls by one. A cut on C is pulled into the premises until C is principal on both sides; then it becomes a cut on a smaller formula.
* *The bound that E asked for:* if both sides are principal, `ch` calls itself with the witness w of the other side. The recursion (`rec_call`, from `rec_size`) allows any function of the model as the bound for the number; here it is m + 1 + w, and w comes from `hdr`, which was defined before without the number m. "w ≤ code of the tree" is not needed.
* *Step* (`step`): every premise has a smaller notation, no larger rank bound, and at most the formula that the rule adds. It is proved by induction on T for a statement with two number parameters.
* *End* (`step_empty`, `pat_of_eps`): put `dg d` nodes `sR` before d. The end sequent is empty and the rank bound is 0, so each last rule is a repetition. The notations of `ch 0`, `ch 0` of it, … descend, and they are a function of the model.

Induction used: Δ⁰₁ statements with number parameters, that is Π⁰₁ induction (`strong1` to `strong3`).

## Modules

| Module | Lines | Content |
|---|---|---|
| `RoadWeakBaseGtzTrm` | 610 | terms, formulas, values, substitution, negation, rank |
| `RoadWeakBaseGtzSum` | 173 | the natural sum of notations below ε₀ |
| `RoadWeakBaseGtzDrv` | 241 | the system PAT: `need`, `Der`, and what they say at each node |
| `RoadWeakBaseGtzTre` | 193 | closed trees, end sequents, notations, rank bounds |
| `RoadWeakBaseGtzRed` | 599 | the reduction, the step, `pat_of_eps` |
| `RoadWeakBaseGtzCtl` | 83 | controls |

**Controls** [Lean, in every model] (`Ctl`): ∀x (x = x) has a derivation with an induction, with exactly this end sequent (`ind_refl`). **Without the condition on a the empty sequent is derivable** (`free_empty`): every D that is closed under the axioms and the rules without that condition contains a d with `need d = 0`. `Der` is not closed under them (`der_not_free`). E's module has the same control as a sentence that RCA₀ refutes (`looseSent_not`), which says more; `free_empty` is the short version for every D.
**Tests** [computation]: `proto-env.py`, the same functions as in Lean, 73,549 steps, no failure; with the value of a at every leaf it fails at once. `proto.py`: 18,823 steps with substitution.

Official build exit 0 for all six; kernel replay in `scratch/replay.out`; axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`. No existing module changed.

## Texts for the main thread (each old text occurs exactly once)

They say only what this note proves. Once E's module is committed and its build has passed, the statement can be the stronger one: RCA₀ derives `epsSent ⟹ patSent` and `ndSent ⟹ patSent` (`eps_pat_prv`, `nd_pat_prv`).

**ROADMAP.md**
Old: `(2) after it, from a contradiction in a named finite system of arithmetic to a descending sequence of codes;`
New: (2) the mathematical part is done: in every model of RCA₀, if no sequence of notations below ε₀ descends, the system PAT has no derivation of the empty sequent (`pat_of_eps` [Lean, no second reader], N:gentzen-rca); the sentence itself and the comparison of PAT with the usual system are separate targets;

**ROADMAP-DETAILS.md**
Old: `The type τ of the codes is larger; the map uses no raised stage [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-30/NOTE.md`; `lanes/main/agents-2026-12-23/lower-phi/NOTE.md`].`
New: The type τ of the codes is larger; the map uses no raised stage [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-30/NOTE.md`; `lanes/main/agents-2026-12-23/lower-phi/NOTE.md`].
- *From ε₀ to a system of arithmetic:* in every model of RCA₀, if no sequence of Cantor normal forms below ε₀ descends, there is no derivation of the empty sequent in the system PAT (`pat_of_eps`; the system is defined by `Der` and `need` in `RoadWeakBaseGtzDrv`). Without the condition on the variable in the rules for ∀ and induction the empty sequent is derivable (`Ctl.free_empty`). Not covered: the sentence for RCA₀, and that PAT is the usual arithmetic [Lean, no second reader: `lanes/main/agents-2026-12-23/gentzen-rca/NOTE.md`].

**lanes/main/weak-base/EXPOSITION.md**: no change before G6.
