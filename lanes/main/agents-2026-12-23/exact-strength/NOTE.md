# exact-strength: the finite statement from the truth of derivable ∃-sentences

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1927-claude-opus56-exact-strength.md` · component 5. No safeguard stopped this work.

**Answer.** The easy direction is in Lean. Let T be the coded system S (ACA₀ with induction for all formulas) together with, for each canonical code c, the formula "no sequence of canonical codes below c descends". RCA₀ and the sentences `RfT θ`, θ bounded, derive `fndSent` and `ftmSent` (`rfn_fnd`, `rfn_ftm`). `RfT θ` says: for each y, if ∃x θ(x, numeral of y) is derivable in T, then it is true.

## Missing

1. **The converse**: that `fndSent` gives `RfT θ` for every bounded θ. It is not proved here (E works on it). Only with it the strength is exact.
2. **T has induction for all formulas.** N:finite-strength names ACA₀ in place of S. That both have the same true ∃-sentences to offer is not proved.
3. **One sentence for each θ**, not one sentence "T is 1-consistent". For the implication one formula is enough, that of `dkT`; but for this one alone the equivalence with `fndSent` says little (section 3).
4. Not proved: that T itself is true on ℕ, as a statement on codes. For the one sentence `RfT dkT` it is (`rft_nat`).
5. No second reader. No separate kernel replay.

## 1. The proof

In a model of RCA₀, nonstandard numbers included; k a number.
1. *A code above all with at most k rows* (`ub_ex`). A canonical code with at most N rows is a number ≤ `cap N` (`le_cap`, `RoadWeakBasePitFin`), so a bounded induction finds the greatest one, c. No statement on finiteness beside this is used.
2. *In ACA₀* (`tree`): if no code with at most k rows is above c, and no sequence below c descends, then for some n there is no descent of n codes, the number i with at most k + i rows. Otherwise the tree of these descents, finitely branching by `cap`, has a path (`Kpi.konig`), and the path without its first member lies below c.
3. *On codes*: `psi_prv` is this as a sentence derivable in ACA₀. So S derives its code (`dv_of_prv`), also at the numerals of k and c (`psi_at`). The premise on c is a true ∃-sentence, so S derives it (`sig_comp`). The premise on descents is an axiom of T.
4. So T derives ∃n `Dk k n` for each k (`tp_dk`). If it is true, there is such an n; for all k this is `fndSent`.

`Dk k n` has a bounded quantifier for the sequence: a list of n codes ≤ `cap (k+n)` is a number ≤ `Rp (cap (k+n)) n`.

## 2. Theorems

Namespace `Exact`, modules `RoadWeakBaseExact{Dec,Tree,Main,Sen,Rfn}.lean`, 632 lines (commits c52751c, 61dabb1, 79feb76, f6f539b, ea21ffe). Axioms: propext, Classical.choice, Quot.sound.

| Name | Statement |
|---|---|
| `Feq.Dec.pCod`, `pcLt` | "canonical code" and the order of codes are ∃x θ, θ bounded, and so are their negations; one formula for all models. Made by script from `RoadWeakBaseFiniteEqArith` |
| `dk_iff`, `fnd_iff` | the bounded form says the same as the finite statement |
| `ub_ex`, `tree`, `psi_prv` | steps 1 and 2 |
| `Ext1 P` | P holds of what S derives, is closed under modus ponens, and holds of the formula for each canonical c |
| `dk_of_ext`, `fnd_of_one` | the theorem for each such P: truth of the ∃x θ, θ bounded, for which P holds gives `fndSent` in the model |
| `TP`, `tp_ext` | the system T: a derivation of S whose end sequent has only x and negations of the formulas for canonical c |
| `RfT θ`, `tru_RfT`, `ar_RfT` | the sentence, what it says, no set variable in it |
| `rft_fnd_prv`, `rft_ftm_prv`, `rft_fnd_pa` | RCA₀ derives `RfT dkT ⟹ fndSent`, `⟹ ftmSent`; the first also in Peano arithmetic |
| `rfn_fnd`, `rfn_ftm` | from the scheme `RFN` = {`RfT θ` : θ bounded, two number variables} |
| `rft_iff_prv` | RCA₀ derives `RfT dkT ⟺ fndSent` |

## 3. A caution on the wording

For the formula `dkT` T derives every instance. So "each derivable instance is true" says there just "each instance is true", and `rft_iff_prv` is immediate from step 4. It must not be quoted as the exact strength. The statement with content is: over RCA₀, `fndSent` is equivalent to the scheme `RFN`; proved here is `RFN` ⟹ `fndSent`.

What is used of others: `cap`, `list_of` (`RoadWeakBasePitFin`), `konig` (`RoadWeakBaseKpiCap`), S on codes and `dv_of_prv` (N:godel-sets), `sig_comp` and `gen` (N:godel-d3). The proof by hand is N:finite-strength, section 2. Not new: the kind of theorem and the argument.
