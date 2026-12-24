# kruskal-above: Π¹₁-CA₀ derives KT(Σ) and the covering of recognized Mixed tapes

24 December 2026, Claude (Opus 5.6), subagent. Section 1 was written before the Lean part.

## 1. The argument by hand

**System.** RCA₀, and for each arithmetical formula θ(a, X, p, V) (no set quantifiers; number parameters p, set parameters V): {a : ∀X θ} exists. With a dummy X this contains arithmetical comprehension.

**Setting**, in a model 𝔐. T is a set of trees (codes, numbers), E a relation of the model on T, transitive. "Sequence" means a function of 𝔐. Bad: no i < j with E(Gᵢ, Gⱼ). Each t in T has a label c(t) < B. Either t is a *leaf*: E(s, t) for each s in T with c(s) = c(t). Or t is a *node* with branches k₁t, k₂t, k₃t in T, smaller than t as numbers, and
- (sub) E(s, kᵢt) gives E(s, t);
- (cong) if c(s) = c(t), s is a node and E(kᵢs, kᵢt) for i = 1, 2, 3, then E(s, t).

**Claim.** No sequence in T is bad.

1. *The set of extendible sequences.* S = {s : there is a bad sequence G in T with G(i) = sᵢ for i < length of s}. **(C1) comprehension for ∀X θ**, for the complement of S: "each X is not a function, or leaves T, or has a good pair, or differs from s below its length". Parameters: T, E, and the set of the entries of s. This is the only use of a set quantifier in the whole proof.
2. *The leftmost branch.* Assume a bad sequence exists; then the empty sequence is in S. From s in S of length n go to s⌢y in S with y least. **(C2) arithmetical comprehension** makes "y is least with s⌢y in S" a condition with set parameters, so primitive recursion of RCA₀ gives the whole branch L. Each beginning of L is in S (induction for a formula with set parameters). So L is in T and bad, and: if G is a bad sequence in T that agrees with L below n, then L(n) ≤ G(n).
3. *Branches.* Let κ be strictly increasing with all L(κ i) nodes, and k one of the three branch functions. Then there are i < j with E(k L(κ i), k L(κ j)). Otherwise let n = κ 0 and G = L(0), …, L(n − 1), k L(κ 0), k L(κ 1), …. G is in T. It is bad: two early members, L is bad; two late ones, by assumption; Lₐ early and k L(κ j) late: E(Lₐ, k L(κ j)) gives E(Lₐ, L(κ j)) by (sub), and a < n ≤ κ j. So L(n) ≤ G(n) = k L(n) < L(n). Only RCA₀ is used.
4. *Thinning.* Let D be an unbounded set of numbers, R a transitive relation of the model on it, such that each strictly increasing sequence in D has i < j with R(κ i, κ j). Then some unbounded D′ ⊆ D has R(a, b) for all a < b in D′. **(C3) arithmetical comprehension** for W = {a in D : no b > a in D with R(a, b)}. An increasing enumeration of W would have no good pair, so W is bounded. Above the bound each a in D has a later b with R(a, b); recursion gives a sequence, transitivity gives all pairs. **(C4) arithmetical comprehension** for its range D′.
5. *Labels.* Some label c₀ < B is taken by L at unboundedly many places: otherwise for each c < B there is a bound for its places, and bounding gives one bound for all c < B. **(C5) arithmetical comprehension** for "all places of the label c are below b". Let D₀ be the set of places of c₀, without the first one. If b is in D₀ and L(b) is a leaf, then E(L a, L b) for the first place a, against badness. So all places in D₀ carry nodes.
6. *End.* Thin D₀ for k₁, then for k₂ (relations E(kᵢ L a, kᵢ L b)), by 3 and 4. By 3 for k₃ there are a < b in the last set with E(k₃ L a, k₃ L b). By (cong) E(L a, L b), against badness.

For KT(Σ): c(t) = i for the constant number i, and P + j for a node with label j; B = P + Q. Transitivity of the embedding: induction on codes. P and Q may be any numbers of the model.

*Source:* the usual proof by a minimal bad sequence; I wrote it from memory, no text was compared.

## 2. What is missing or weak

- PI1 is an upper bound only: the sentences are derivable there. Nothing is said on whether less is enough, for `ktSent`, `codSent`, `covSent` or the finite forms.
- No second reader yet. The definitions to read are few: `PI1`, `PiCA`, `badF` in `RoadWeakBaseKpiAx`; the sentences are the old ones and have readers.
- Derivability is existence (`Prv` through the completeness theorem); no derivation is written down.
- `KpiMain`, `KpiCap`, `KpiFfm` import modules of Gemini and Dot through older modules (409 `Gemini*`/`Dot*` modules in all). None is used, see section 4.
- The finite forms get no bound for n.

## 3. Results [Lean]

Modules `RoadWeakBaseKpi{Ax, Thin, Min, Main, Cap, Ffm}`, namespace `LogicUnity.CrossRepo.WeakBase.Kpi`.

**The system.** `PI1 := RCA ∪ {χ | ∃ m k, ∃ θ : Fml Tm (m+1) (k+1), Arith θ ∧ χ = compAx θ.allS}`: for each θ without set quantifiers, with m number parameters and k set parameters, the closure of ∃Y ∀a (a ∈ Y ↔ ∀X θ(a, X, p, V)). One set quantifier ∀X in front, no block and no Σ¹₁ or higher form; these are not needed here.
- `pi1_iff : Mod 𝔐 PI1 ↔ RCA0 𝔐 ∧ PiCA 𝔐`, where `PiCA 𝔐` is the scheme for all θ, all parameters V in the sets of 𝔐 and p in its numbers.
- `pi1_nat : Mod standard PI1`: ℕ with all sets is a model.
- `pi1_aca : Mod 𝔐 PI1 → Mod 𝔐 ACA`.

**Part 1.**
- `kt_pi (A : PiCA 𝔐) (P Q : 𝔐.N) : KT 𝔐 P Q`, in each model of RCA₀; P constants and Q labels with three branches, also nonstandard numbers.
- **`pi1_kt : Prv PI1 ktSent`**, **`pi1_cod : Prv PI1 codSent`**, **`pi1_cov : Prv PI1 covSent`**. The last two by `kt_cod_prv`, `kt_cov_prv`.
- General parts: `leftmost` (the minimal bad sequence, for any sets T, E of the model), `thin`, `often`, `good_of` (Kruskal for a set T with a label function below B, leaves and three branch functions).

**Part 2.** It was cheap.
- **`cov_ffm_aca : Prv ACA (covSent ⟹ ffmArSent)`**, `kt_ffm_aca : Prv ACA (ktSent ⟹ ffmArSent)`, `pi1_ffm : Prv PI1 ffmArSent`; with the bound k + i in place of 2^(k^(i+1)): `cov_flm_aca : Prv ACA (covSent ⟹ flmArSent)`, `pi1_flm : Prv PI1 flmArSent`. In the models `ffm_of_cov` has any function B(i) of the model as bound.
- *What bounds the codes.* `sb_RR`: in the rows R_k(p) of a legal source, on every level k, each row has at most 6 entries and a second component ≤ 3, and the entries of row number n are ≤ n + 5 (RCA₀ only; induction on p, along the clauses for the base, Bl, L and the word). A recognized tape is the stem and the rows of the source that the parser finds (`rcg_rows`). So with at most N rows all entries are ≤ N + 5, and `list_cap` bounds lists with a bounded number of bounded entries (`rcg_cap`). `list_cap` is an induction over a formula with set parameters from arithmetical comprehension. The bound `can_le` of `RoadWeakBaseBatBnd` was not usable, since it is for canonical sources only.
- *The infinite sequence* (`konig`): "s has continuations of all lengths" is arithmetical; by the bound for place n and bounding, one next member works for all lengths; recursion.

## 4. Checks

- Official build of the six modules: exit 0 (`scratch/build3.log`), no `sorry`; `#print axioms` of the eight derivability theorems: propext, Classical.choice, Quot.sound.
- **No Gemini or Dot constant.** `scratch/closure2.lean` follows all constants in types and values from each final theorem (with constructors and recursor rules) and lists those declared in a module whose name contains `Gemini` or `Dot`. The list is empty for `pi1_kt`, `pi1_cod`, `pi1_cov`, `cov_ffm_aca`, `kt_ffm_aca`, `pi1_ffm`, `cov_flm_aca`, `pi1_flm`, `ffm_of_cov`, `pi1_allKT`, `pi1_nat`, `pi1_iff`, `pi1_aca`; no constant was missing (`scratch/closure2.log`). Control: for a theorem of `GeminiFiniteProofL1` the script lists it. The sources of the project modules that are used do not mention Gemini either, except for the remark in `KpiMain`. **Such modules are imported, though not used**: `RoadWeakBaseFinTree` imports `GeminiFiniteProof*` for a section on ℕ. `KpiAx`, `KpiThin`, `KpiMin` import none.
- Kernel replay (leanchecker) of the six modules, after the last build: exit 0 for all (`scratch/replay.log`, `scratch/replay2.log`).

## 5. Texts for the pages (old → new; not applied)

Grade for all: [Lean, no second reader yet].

**ROADMAP.md**, row FINITE PROOF. Old: "`cov_nt_prv` [Lean; N:kruskal-case, second reader N:reader-1]), and the strength of KT(Σ);" New: "`cov_nt_prv` [Lean; N:kruskal-case, second reader N:reader-1]), and the strength of KT(Σ) (an upper bound: Π¹₁-CA₀ derives KT(Σ), the well-order and the covering of recognized tapes, `pi1_kt`, `pi1_cod`, `pi1_cov` [Lean, no second reader yet; N:kruskal-above]);"

**ROADMAP-DETAILS.md**, Calibration. Old: "This is more than the lower bound needs; the strength of KT(Σ) is not known here." New: "This is more than the lower bound needs; the strength of KT(Σ) is not known here.
- *A system that derives them:* Π¹₁-CA₀, here RCA₀ with comprehension for ∀X θ, θ without set quantifiers, number and set parameters allowed (`PI1`; ℕ with all sets is a model, `pi1_nat`), derives KT(Σ), the well-order of the canonical codes and the covering principle for recognized tapes (`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain`). ACA₀ derives that the covering principle implies its finite form (`cov_ffm_aca`, `cov_flm_aca` in `RoadWeakBaseKpiFfm`), so Π¹₁-CA₀ derives the finite form (`pi1_ffm`, `pi1_flm`). These are upper bounds only [Lean, no second reader yet; N:kruskal-above]."

**weak-base/EXPOSITION.md**, section 6. Old: "- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. About the conclusion," New: "- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. From above: Π¹₁-CA₀, that is RCA₀ with the axioms "the set of all a with ∀X θ(a, X) exists" for θ without set quantifiers, derives KT(Σ), and so the well-order of the canonical tapes and the covering principle [`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; no second reader yet]. It is not claimed that so much is needed. About the conclusion,"

**The same page**, paragraph "It is true". Old: "It works in the same way for any other bound on the rows that depends on k and i only." New: "It works in the same way for any other bound on the rows that depends on k and i only. The argument can be carried out in ACA₀, that is RCA₀ with comprehension for formulas without set quantifiers: ACA₀ derives that the covering principle implies the finite form [`cov_flm_aca` in `RoadWeakBaseKpiFfm.lean`; no second reader yet]. There a bound for the codes is needed: after the first three rows of a tape each row has at most six entries, and in row number n, counted from 0, they are at most n + 5 [`sb_RR`]."

## 6. Addition: the sentences are true on ℕ, by soundness [Lean]

Module `RoadWeakBaseKpiNat`: `nat_of_pi1 : Prv PI1 φ → Tru standard φ`; **`kt_true`, `cod_true`, `cov_true`, `ffm_true`, `flm_true`**: `ktSent`, `codSent`, `covSent`, `ffmArSent`, `flmArSent` are true in ℕ with all sets. No hypothesis is left.

- Official build exit 0 (`scratch/build4.log`), the three standard axioms, kernel replay exit 0 (`scratch/replay3.log`).
- *Script with the author list* (`scratch/closure3.lean`, `closure3.log`; the list is a copy of `explore-1/scratch-main/gem.txt`, 345 names, plus every module with `Gemini` or `Dot` in its name). No module of the list occurs in the five new theorems, in the eight of section 3, or in `pi1_nat`, `pi1_iff`, `pi1_aca`, `ffm_of_cov`, `pi1_allKT`. 99 modules of the list are imported and not used.
- Control: `ffmArSent_nat` and `flmArSent_nat` use 15 modules of the list, as in `Main.log`, and also 30 modules `Dot*`, which that list does not contain.
- **Not covered:** `flm_tapes`, the same statement for tapes as finite tables, is derived from `ffmB_nat`, the older proof, so it still goes through those modules. So does `ffm_nat`. Existing modules were not changed.

**Text for `weak-base/EXPOSITION.md`**, "It is true". Old: "On the usual numbers the finite form holds, with no hypothesis left [`flmArSent_nat`; for tapes as finite tables, without codes, `flm_tapes`]." New: "On the usual numbers the finite form holds, with no hypothesis left [`flm_true` in `RoadWeakBaseKpiNat.lean`, by soundness: Π¹₁-CA₀ derives the sentence, and the usual numbers with all sets are a model; no second reader yet. An older proof is `flmArSent_nat`; for tapes as finite tables, without codes, `flm_tapes`]."

**Text for `lanes/main/PROVISIONAL-GEMINI.md`**, section 4. Old: "One exception, in the proof only: that the finite form is true on ℕ (`ffmArSent_nat`, `flmArSent_nat`) uses 15 older modules that notes ascribe to Gemini, among them `RnRespectingForestWQO`. Lean checks these proofs, and the two statements use no definition from them." New: "One exception, in the proof only, and now avoidable: the older proofs that the finite form is true on ℕ (`ffmArSent_nat`, `flmArSent_nat`, and `flm_tapes` for tapes as finite tables) use 15 older modules that notes ascribe to Gemini, among them `RnRespectingForestWQO`, and 30 modules `Dot*`. Lean checks these proofs, and the two sentences use no definition from them. The same two sentences have a second proof without any of these modules, by soundness from Π¹₁-CA₀ (`ffm_true`, `flm_true` in `RoadWeakBaseKpiNat`; N:kruskal-above, section 6; no second reader yet). For `flm_tapes` there is only the older proof."
