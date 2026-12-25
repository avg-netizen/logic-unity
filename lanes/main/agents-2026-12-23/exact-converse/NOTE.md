# exact-converse: the exact strength of the finite statement over RCA₀

24 December 2026 · Claude (Opus 5.6), two subagents (C: `exact-strength`, E: `ti-bounds`) · claim `2026-12-24-1942-claude-opus56-exact-converse.md` · component 5. No safeguard stopped this work.

**The finite statement** `fndSent`: for every k there is n such that no n canonical codes descend in which the code number i has at most k + i rows. `ftmSent` is the finite form of Kruskal's theorem for the terms over c, g, f; RCA₀ derives that the two are equivalent (N:finite-equivalence).

**T₀** is ACA₀ together with, for each canonical code c, the formula `Nd c`: no sequence of canonical codes below c descends. **T** is the same with induction for all formulas. For a formula θ(x, y) with bounded quantifiers only and without set variables let `RfT₀ θ` be the sentence: for every y, if ∃x θ(x, y), with the numeral of y put in, is derivable in T₀, then it is true. `RfT θ` is the same with T.

**Answer** [Lean]. Over RCA₀ the following have the same theorems (`strength`):
1. `fndSent`;
2. `ftmSent`;
3. the scheme `RFN₀`: all sentences `RfT₀ θ`;
4. the scheme `RFN`: all sentences `RfT θ`.

So the finite statement says over RCA₀ exactly that T₀ derives no false sentence ∃x θ (1-consistency), as a scheme with one sentence for each θ. Induction for all formulas in T₀ makes no difference here.

**T₀ and T do not derive the finite statement** [Lean]. Take ACA₀, or ACA₀ with induction for all formulas, and the axiom `Nd c` for each number c that is a canonical code on ℕ. This theory derives neither `fndSent` nor `ftmSent` (`aca_nd_finite`, `ndx_finite`). The reason is Gödel's second theorem for the predicate "derivable in T".

## Missing

1. **A scheme, not one sentence.** "T₀ derives no false sentence of this form", with a truth predicate for bounded formulas, is not written down.
2. **T₀ and T are calculi on codes**, defined inside RCA₀. By theorem: what ACA₀ derives, T₀ derives, in every model of RCA₀ (`dv_of_prv₀`); the derivations of T₀ are derivations of T. That T₀ derives nothing more than ACA₀ with the `Nd c` is only read off its rules.
3. No conservation is claimed. In particular nothing is said about which other sentences T₀ and T have in common.
4. The canonical codes c in T₀ and T are all codes of the model, also nonstandard ones. The theories in `ndx_finite` and `aca_nd_finite` have the axioms for the codes of ℕ only; what they derive, T derives on codes (`tp_of_ndx`).
5. **Not new as a kind of theorem.** For notations of a theory it is due to Friedman and Smith; see the source note in N:finite-strength. No claim of priority.
6. No second reader yet. No separate kernel replay.

## 1. From the scheme to the finite statement (C)

N:exact-strength. In T₀: if c is above all codes with at most k rows, `Nd c` and König's lemma give n for k. So T₀ derives the instance for each k, and by the scheme it is true. Modules `RoadWeakBaseExact{Dec,Tree,Main,Sen,Rfn,Aca,AcaRfn}.lean`; `rfn₀_fnd`, `rfn_fnd`.

## 2. From the finite statement to the scheme (E)

In a model of RCA₀ with the finite statement; y, c and derivations may be nonstandard. Suppose T derives ∃x θ at y, and this is false.

1. *A second calculus* (lane `ti-codes`, `RoadWeakBaseRac*`): S (ACA₀ with induction for all formulas) with a function symbol χ for the order of the canonical codes and the rule of transfinite induction, for all formulas, along each canonical code.
2. *U.* This calculus has no axiom that ties χ to the order written as a formula `ltF`. So we use the sentence U: ∀x ∀y (`ltF`(y, x) → χ(y, x) = 1). It is true.
3. *`Nd c` from the rule.* ACA₀ derives: if c is a canonical code and transfinite induction for sets along `ltF` holds below c, then `Nd c` (`psiT_prv`; the set is that of the numbers that the sequence does not take). The rule gives this induction, with U (`ti_at`). So the second calculus derives {`Nd c`, ¬U, ¬(numeral of c = constant c)} for each canonical code c (`nd_at`).
4. *Cuts.* The derivation in T is one in S with end sequent ∃x θ and formulas ¬`Nd c`. These are cut away one after another, by induction in the model (`cut_nd`). What is left are ∃x θ, ¬U and inequations ¬(numeral of c = constant c), all false.
5. *No such derivation.* The reduction of a derivation whose end sequent has only false formulas always has a premise of the same kind (`safe_desc`). Its heights are notations that descend for ever, and the weight of the i-th is at most 2^(k^(i+1)) (N:ti-bounds). The finite statement excludes this (`no_safe`).

χ, U and the rule occur in the proof only, not in the statements.

## 3. Theorems of part 2 [Lean]

Namespace `Rac.Tib`. `RoadWeakBaseTibC{Code,Tree,Desc,Path}.lean`: the size bound for the second calculus. `RoadWeakBaseTibC{Dv,Emb,Cod,Val}.lean`: its rules, S inside it, codes of formulas, false formulas; made by script from the modules for the system with notations below φ(1,0,0,0) (`ti-bounds/scratch/mkccod.py`). `RoadWeakBaseTibC{Nd,Rfn,Aca}.lean`: steps 2 to 5 and the sentences.

| Name | Statement |
|---|---|
| `psiT_prv`, `ti_at`, `nd_at` | step 3 |
| `nn_cls` | the false parts of ¬U |
| `cut_nd`, `no_safe` | steps 4 and 5 |
| `tp_true` | in every model of RCA₀ with the finite form for terms: what T derives of the form ∃x θ(x, y) is true |
| `fnd_rft`, `ftm_rft` | RCA₀ derives `fndSent ⟹ RfT θ` and `ftmSent ⟹ RfT θ`, for each bounded θ |
| `fnd_rft_pa` | Peano arithmetic derives the first |
| `fnd_rft₀`, `ftm_rft₀` | the same with `RfT₀ θ` |
| `rfn_eqv`, `strength` | the equivalence above |
| `rfn_nat` | every `RfT θ` is true on ℕ |

Module `RoadWeakBaseTibCGod.lean`, namespace `Exact`:

| Name | Statement |
|---|---|
| `NDx`, `ndx_nat` | ACA₀ + induction for all formulas + `Nd c` for each code c of ℕ; its axioms are true on ℕ |
| `condND` | the conditions for Gödel's second theorem, for `NDx` and "derivable in T" |
| `fnd_bn_prv`, `ftm_bn_prv` | RCA₀ derives: the finite statement implies that T does not derive ⊥ |
| `ndx_finite`, `aca_nd_finite` | `NDx` and ACA₀ + `Nd c` derive neither finite statement |

**Checked.** Official builds passed: `TibCVal` 7157 jobs, `TibCRfn` 7224 jobs, `TibCAca` with `TibCGod` 7257 jobs, exit 0 each. Axioms of the main theorems: propext, Classical.choice, Quot.sound (`ti-bounds/scratch/ax3.txt`, `ax4.txt`). Commits: 8c3ed4c, fa5dcf1, eb21a18; part 1: be7d9e9 and N:exact-strength.

**Rests on.** C: `TP`, `RfT`, `RFN`, their versions for ACA₀, and part 1. A: the second calculus and its reduction (N:ti-codes). D: codes of formulas (N:godel-ti). N:finite-strength, N:finite-equivalence, N:ti-bounds.

Texts for the pages: `texts.py` (checks; `--apply` for the main thread).
