# audit-models: second reader for the calculus of closed sets in models of RCA₀

24 December 2026, Claude (Opus 5.6), subagent; a session of the same model as the author of the modules. Read: `clos-models`, `clos-models-2`, the 22 modules `RoadWeakBaseClos*`, `RoadWeakBaseClt*` and the base. No module is changed. Grades: [Lean] in a module, [scratch] Lean in `scratch/` only, [hand], [memory] = Simpson's book not opened.

## 1. Verdict

**I found no error in a definition or a theorem.** Three texts say slightly more, or less, than is stated in the modules, and some are out of date (section 5).

1. **"One function to all least copies ⇔ ACA₀" is about another notion of pattern than the rest of the table.** `ClosFun` takes a pattern as a closed tuple of names over the numbers; the other rows take data D with `AxD`. The version for data is true too: `ca_iff_closD` [scratch].
2. **"Occurrence is decided" is not stated.** `occ_names` says when D occurs. That along each linear order the patterns that occur form a set of the model is true: `occ_set` [scratch]. The proof distinguishes whether the order has m elements for every m, so it gives no uniform rule.
3. **A "finite closed set" is an increasing tuple** in `rep_names`. For a finite set in any other form, one sorts it first (`sort_ex` [Lean]); the combination is not stated. `hull` gives a closed set around a finite set without new seeds, but does not say that it is the least one.
4. `clos-models/NOTE.md`, point 2.7, says less than is proved: comprehension for all arithmetical formulas is there as a scheme (`Ari.sig0` with `set0`).

## 2. The model

| Question | Answer |
|---|---|
| Basic axioms | the eight of Simpson, I.2.4 [memory] |
| Induction | for ∃x θ, θ bounded, with number and set parameters. The axiom for sets follows |
| Comprehension | for P with one Σ⁰₁ and one Π⁰₁ form, with parameters |
| Is `Sig0` too wide or too narrow? | **Neither.** I wrote a syntax of terms and bounded formulas with parameters (∧, ∨, ¬, →, bounds < and ≤, the bound a term without the new variable). `Sig0 P` holds iff such a formula defines P: `sig0_iff` [scratch] |
| Does `RCA0` ask for more or less than the axioms? | No. The two schemes for formulas follow (`ind_formula`, `comp_formula`), and conversely the eight axioms with the two schemes give `RCA0` (`rca_of_formulas`) [scratch] |
| Structures | the set variables range over subsets of N. Every two-sorted structure is equivalent to such a one, since the language has no equality between sets [hand] |
| Is it empty or trivial? | No: ℕ with all sets, and ℕ with the computable sets, are models [Lean]. No nonstandard model is constructed |

So the point where an error would spoil everything is in order.

## 3. The notions

- **Nonstandard numbers.** In the modules for all models no Lean list and no Lean number occurs in a definition or statement, except as the number of free variables of a formula. Lengths, entries, places, exponents, the number of places of D and the tables of D are numbers of the model. Finite sequences exist by `exists_seq`, a Σ⁰₁ induction over the length, so also for nonstandard length. Equality of codes is equality of sequences (`IsSeq`, `seq_ext`).
- `Lin`, `WO`: a strict order on a set of the model; only sequences of the model count in `NoDescent`. This is Simpson's notion [memory], and well-foundedness on ℕ with all sets (`wo_true`).
- `NmD`, `NmL`: nonincreasing lists of terms (seed or none, nonincreasing list of numbers), lexicographic. `AddR`, `MulR`, `ClP`, `One`, `Mrk`, `Nxt`: read against `fsN`; the seven relations are the same.
- `Axm`: compared with `Axs` line by line. All conditions are there, with 0 and 1 for z and o and all quantifiers below n; `1 < n` replaces the existence of z and o. In each model `axD_iff` confirms it: D satisfies the list iff it has a closed copy along the numbers of the model.
- `AxD`: tables with entries 0 and 1; unused arguments are 0. Needed for "one datum for each closed set", and correct for the three arities.
- `CopD`, `LeaD`, `GoodO`, `KeepsD`, `Shf`: as in the note. `KeepsD` and `rec_names` speak about maps that are functions of the model.
- `MinCop`: minimal for the order place by place. `BSig2`: the usual scheme, with parameters. `SigmaCA`: Σ⁰₁ comprehension with parameters; with `Ari.sig0` this is ACA₀.

## 4. The table of `clos-models-2`, section 6

Statements printed from the compiled modules (`scratch/St.log`, `scratch/StN.log`).

| Row | Verdict |
|---|---|
| finite closed sets = copies, `rep_names` | right, for increasing tuples; every linear order |
| closed supersets, `hull` | right; "least" is not claimed there and not proved |
| `uniq_names`, `iso_names` | right; need only the normal form `Fm`, not the list |
| `occ_names` | right; m may be nonstandard |
| `rec_names`, `shift_uniq` | right; the marks are fixed |
| `leaD_ex` | right; for well-orders |
| `good_iff_least` | right; for linear orders, both directions |
| `cmp_names`, `agree_names` | right; the hypothesis is that the least copies exist; `cmp_wo` gives them for well-orders |
| `min_iff`, `wo_iff` | right |
| `ca_iff_clos` | right, with point 1 of section 1 |
| `can_fun` | right; along ω every pattern occurs |
| `no_least_all` | right; it gives two copies with no common lower one among them, so the set of the two has no least element |

**The proofs of the equivalences.**

| Direction | What is used |
|---|---|
| ACA₀ ⇒ one function | Each least copy exists in RCA₀: least value of the last element (from `WO`, by recursion), then an exchange. "c is the least copy of y" is Π⁰₁ and becomes bounded by arithmetical comprehension |
| one function ⇒ ACA₀ | Flat patterns 0, 1, m seeds; their least copies give the first m elements of any infinite well-order. Along the order of the points (n,0) and (n,s+1), s the least witness, the first 2n+3 elements decide the Σ⁰₁ statement for n. Then Δ⁰₁ comprehension, and a bounded induction for the count 2n+3 |
| BΣ⁰₂ ⇒ minimal | A descending sequence by recursion; at each seed place and mark place it becomes constant (no descending sequence in X; Σ⁰₁ least number for marks); BΠ⁰₁ gives a common stage |
| minimal ⇒ BΣ⁰₂ | The approximations g(i,u) to the least witnesses give a well-order; that it is one uses the witnesses, not the bound. The set of the flat copies is bounded because the stage is below the code. A minimal copy contradicts the failure of the bound |
| ACA₀ ⇒ N(X) well-ordered | "constant from n on in the first i entries" is Π⁰₁ and becomes bounded; then Σ⁰₁ induction and two least elements in X |
| N(X) well-ordered ⇒ ACA₀ | If the range of an injective f is not a set, the order of the stages is a well-order: a descending sequence would consist of true stages and give the range by Δ⁰₁ comprehension. The names of the stages that look true descend (`nam_desc`; here f must be injective), against the hypothesis |

No step uses more than `RCA0` and the named principle: every set is made by `comprehension`, directly or in `set0`, `relSet_mem`, `fun1`, `rec_ex`, and the kernel checks the hypotheses. Lean's own choice defines some functions (`fst`, `snd`, remainder, `prd`) and appears in a few proofs; in the places I read, such a function enters a formula only as `Fn0`, that is with a bound and a bounded graph, and the kernel checks this hypothesis.

**"Provable in RCA₀".** `RCA0 𝔐 → φ(𝔐)` for all 𝔐, with φ a formula, gives a proof by the completeness theorem [hand]. The statements of the table are formulas; `SigmaCA` and `BSig2` are schemes, and for them the equivalence passes to theories by compactness. Not in Lean: the statements as formulas, and the completeness theorem. So the wording "true in every model of RCA₀ [Lean]; provable by the completeness theorem [hand]" is right, and "formal proofs in RCA₀" would be wrong.

## 5. Corrections

Each old sentence occurs exactly once (`scratch/count.log`).

**`ROADMAP.md`**

Old:
> all of it, for names, true in every model of RCA₀ [Lean, not audited, N:clos-models-2]; provability by the completeness theorem, not formal.

New:
> all of it, for names, true in every model of RCA₀ [Lean, second reader N:audit-models]; so provable in RCA₀ by the completeness theorem [hand].

**`ROADMAP-DETAILS.md`**

Old:
> All parts of the level hold in every model of RCA₀ [Lean, not audited, see below].

New:
> All parts of the level, for names, hold in every model of RCA₀ [Lean, second reader, see below].

**`ROADMAP-DETAILS.md`**

Old:
> [Lean, modules `RoadWeakBaseClos*` and `RoadWeakBaseClt*`, not audited; `lanes/main/agents-2026-12-23/clos-models-2/NOTE.md`]

New:
> [Lean, modules `RoadWeakBaseClos*` and `RoadWeakBaseClt*`, second reader `lanes/main/agents-2026-12-23/audit-models/NOTE.md`; `lanes/main/agents-2026-12-23/clos-models-2/NOTE.md`]

**`ROADMAP-DETAILS.md`**

Old:
> On ℕ the coded notions are the usual ones (`ax_dp`, `copD_true`, `cmp_true` and others). "In every model" is provability by the completeness theorem, not proved here;

New:
> On ℕ the coded data, copies, shifts, comparison and orders are the usual ones (`ax_dp`, `copD_true`, `shf_true`, `cmp_true`, `wo_true`). The axioms are the usual ones: `Sig0` is exactly the class of bounded formulas with parameters, and in `ca_iff_clos` patterns may also be given as data (both second reader, Lean in scratch only). By the completeness theorem the statements are then provable in RCA₀; this step, and the statements as formulas, are not in Lean;

**`ROADMAP-DETAILS.md`**

Old:
> [Lean, not audited, `RoadWeakBaseCltOrd.wo_iff`]

New:
> [Lean, second reader N:audit-models, `RoadWeakBaseCltOrd.wo_iff`]

**`ROADMAP-DETAILS.md`**

Old:
> the parts of `clos` and of `rep S` for ω·ξ are provable in RCA₀ [hand],

New:
> the parts of `clos` hold for names in every model of RCA₀ [Lean], those of `rep S` for ω·ξ are provable in RCA₀ [hand],

**`lanes/main/stage-3/STATE.md`**

Old:
> The level and the three equivalences (ACA₀ twice, BΣ⁰₂) are proved in every model of RCA₀ (`clos-models`, `clos-models-2`); derivations in a formal system are missing.

New:
> The level, for names, and the three equivalences (ACA₀ twice, BΣ⁰₂) are proved in every model of RCA₀ (`clos-models`, `clos-models-2`; second reader `audit-models`); derivations in a formal system are missing.

**`lanes/main/stage-3/EXPOSITION.md`**

Old:
> Other calculi were not examined.

New:
> For orders with one named map there is an analysis by hand, not in Lean; the remaining calculi were not examined.

**`lanes/main/agents-2026-12-23/clos-models/NOTE.md`**

Old:
> here it is proved for one more number quantifier at a time (`all_sig0`, `ex_sig0`), not as a scheme.

New:
> here it is proved for all arithmetical formulas (`Ari.sig0`, with `set0`).

The first note `clos-models/NOTE.md`, section 2, points 1 to 4, is overtaken by `clos-models-2`; a line at its top saying so would help.

## 6. Not checked

- The proofs of `crt`, and of the modules `CltLaw`, `CltAx`, `CltReal`, `CltDat`, `CltOcc`, `CltRec`, `CltCmp`, `ClosName`, `ClosRen`, `ClosCopy`, `ClosTrue`, `CltTrue` were not read line by line; I read their definitions and the statements of the main theorems. The kernel accepts them.
- What the author says about the induction used in recovery ("one Σ⁰₁ induction") I did not follow in the proof.
- The rows still marked [hand]: one fixed pattern and minimal elements; first elements given as a sequence.
- Simpson's book was not opened; the comparison is from memory. The literature for `wo_iff` was not compared.
- I did not run a new official build. My checks use the compiled modules; the logs of both notes say exit 0.
- A reader who is not a session of this model is still missing.

## 7. Checks

`scratch/Syn.lean` (`sig0_iff`, `rca_of_formulas`), `scratch/Extra.lean` (`ca_iff_closD`, `occ_set`): exit 0, only the three standard axioms. `leanchecker` for seven modules (`Model`, `Omega`, `ClosMain`, `CltMin`, `CltOrd`, `CltRec`, `CltCmp`): `scratch/replay.log`. The 15 main theorems and `computable_model`: only the three standard axioms (`scratch/St.log`). In `scratch/St.log` some names are reported as unknown, because I had left out the namespace `Std`; they are in `scratch/StN.log`.

Useful next: move `Syn.lean` and `Extra.lean` into modules, if agent B wants to build on them.
