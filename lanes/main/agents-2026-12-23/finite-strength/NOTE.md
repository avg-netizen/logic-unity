# finite-strength: how strong the finite statement on terms is

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1723-claude-opus56-finite-strength.md` · component 5. No safeguard stopped this work.

**Answer.**
1. *Which system* [hand, with sources]. The system that belongs to `ftmSent` and `fndSent` is T = ACA₀ + {"the codes below c are a well-order" : c a canonical code}. Expected: over RCA₀, `ftmSent` ⟺ `fndSent` ⟺ "every sentence ∃x θ, θ bounded, that T derives is true" (1-consistency of T). From right to left is the easy direction; a proof by hand is in section 2. From left to right is the hard one.
2. *The hard direction for a part of T* [Lean]. RCA₀ derives: by `fndSent`, each sentence ∃x θ that is derivable in the coded Peano arithmetic PAT is true. Also with a parameter, and for ∀y ∃x θ.

## Missing

1. **The full equivalence is not in Lean, in neither direction.** The Lean theorem is about PAT, a small part of T.
2. **One theorem for each θ, not one sentence for all θ.** A single sentence "PAT is 1-consistent" needs a truth definition for bounded formulas on codes, or a universal bounded formula with its laws in PAT. Neither is done.
3. **The system is PAT**, the sequent system of `patArSent`. For the usual axioms and rules on codes (`HDer`) the library carries over only derivations of ⊥ (`hder_bot`).
4. **The system S with set variables: not done**, since it does not come for nothing (section 4).
5. No claim that some function is not provably total. The theorem with a parameter (`fnd_rfn`) is the form that such an argument uses.
6. In section 2: the ordinal of T and the conversion of type φ(1,0,1,0) are from memory; the papers of Smith and of Friedman/Simpson were not opened; that our notations are "reasonable" in Smith's sense is not checked.

## 1. The theorems [Lean]

θ is bounded and has no set variable. `Bp φ` is "the code of φ has a derivation in PAT" (N:godel-conditions).

| Name (namespace `Sound`) | Statement |
|---|---|
| `fnd_sound`, `ftm_sound`, `ftc_sound` | RCA₀ derives `fndSent ⟹ (Bp (∃x θ) ⟹ ∃x θ)`; the same from `ftmSent`, and already from `ftcSent` (terms over a constant and one symbol with three places) |
| `ftc_sound_iff` | with ⟺ in place of the last ⟹; the other direction is `sig_comp` (N:godel-d3) |
| `fnd_sound_all` | the same for ∀y ∃x θ |
| `fnd_rfn`, `ftc_rfn` | RCA₀ derives `fndSent ⟹ Rfn θ`, where `Rfn θ` is ∀y ("∃x θ(x, numeral of y) has a derivation in PAT" ⟹ ∃x θ(x, y)); `tru_Rfn`: what it says in a model |
| `sound_pa` | `fnd_sound` and `fnd_rfn` as derivations in Peano arithmetic `PAx` |
| `dv_true` | in every model of RCA₀ with `Fin3 Tcf`: if `Dv {gc (nm ∘ v) (∃x θ)}`, then ∃x θ holds at v; all numbers, also nonstandard ones |
| `no_safe`, `safe_desc` | the general form: no derivation in PAT has an end sequent that lies in a set of false formulas (`Safe`) |

Modules `RoadWeakBaseSound{Path,Val,Sen}.lean` (commits 0c9de46, 7ebf74b). Official build passed (`scratch/build-short.txt`, 7173 jobs). Axioms: propext, Classical.choice, Quot.sound.

**The proof. No new pass through the reduction was needed; a parameter in the old one is enough.** `Gtz.step` holds for any end sequent, `Fnf.step_wg` for any premise with a number up to its bound.
- Let W be a set of closed formulas such that no true equation or inequation is in W; with ∀ or ∧ some part is in W; with ∃ or ∨ all parts are in W. If the end sequent lies in W, then the last rule is no axiom, and one premise again lies in W. So the reduction goes on for ever, and its notations descend.
- W for ∃x θ without a true instance: the formula itself, and all false formulas among the parts of θ and ¬θ at numbers ≤ S, where S grows along the reduction (`fam`, by recursion on θ outside the model). So no truth definition is needed.
- The size: the number of the premise is at most the code of the formula, and that is at most (R+2)^(16^Y) for the largest number R in the tree and a constant Y (`ev_code`, `in_code`). So the bound 2^(k^(i+1)) stays, and `Fnl.slow` applies.

## 2. The exact strength

**The quoted theorem** [source, read]. G. Lee, J. Korean Math. Soc. 51 (2014), Theorem 2.1, there ascribed to Friedman and Smith: in ACA₀ the following are equivalent: the finite statement for the notations with ‖βᵢ‖ ≤ k + i; the finite statement for a well-partial-order Q; 1-consistency of T; Π⁰₂-soundness of ACA₀ + {WO(β) : β ∈ B}. The last clause names the system, so the candidate is the one of the theorem.

**Its conditions, and ours.**

| Condition | Here |
|---|---|
| B is a primitive recursive notation system for the ordinal of T | codes with their order: functions of the model with recursion clauses [Lean]; type φ(1,0,1,0) [Lean `qi_type`, name of the ordinal by hand]; the ordinal of ACA₀ + {WO(β) : β < α} is α if α is closed under β ↦ ε_β, as φ(1,0,1,0) is [from memory] |
| each {β : ‖β‖ ≤ n} is finite, with an elementary bound for its size | ‖c‖ = number of rows; a code with n rows has a term with at most 2^(4n²) symbols over c, g, f (`sy_le` [Lean]), so there are finitely many [hand] |
| Q is a primitive recursive well-partial-order with the ordinal of T as its maximal order type | terms over c, g, f with embedding; order type [hand, N:kruskal-sizes] |
| the notations are "reasonable" (Smith) | not checked; I have not seen the definition |

For the equivalence of the two finite statements the order type of Q is not needed here: `ftm_fnd_iff_prv` [Lean].

**The easy direction** [hand]: 1-consistency of T ⟹ `fndSent`, over RCA₀.
1. Fix k. There are finitely many codes with at most k rows; let c be the largest. That all codes with at most k rows are ≤ c is a bounded true statement, so T derives it.
2. In T: suppose that for each n there is a descent of n codes, the i-th with at most k + i rows. At each place there are only finitely many such codes, so these descents form a tree with bounded branching. ACA₀ gives an infinite descent. It starts at or below c. This contradicts the axiom that the codes below c are a well-order.
3. So T derives ∃n D(k, n) for each k, where D(k, n) says "no such descent of length n" and can be written as a bounded formula with a further ∃. The derivation is found from k by an elementary function, so RCA₀ derives this for all k together. By 1-consistency ∃n D(k, n) is true for all k. That is `fndSent`.

**The hard direction**: `fndSent` ⟹ 1-consistency of T. Over ACA₀ it is the quoted theorem, if the conditions hold. A direct proof over RCA₀ would be section 1 for a larger system: S with transfinite induction along the codes. The library has such a system for notations below φ(1,0,0,0) (`RoadWeakBaseRam*`). Needed beyond that: (a) notations and induction up to the codes, (b) size bounds for these trees, (c) the step from S to false formulas (section 4).

## 3. What is new and what is not

Not new: the kind of theorem, the system, and the method (Gentzen's reduction with an end sequent ∃x θ). Here: the derivation in RCA₀, from the finite statement for few symbols, checked in Lean.

## 4. The system S with set variables

`Gts.step` also holds for any end sequent, so the argument with W carries over. Not for nothing:
- The trees for C, ¬C have no record of the numbers in C, so `in_code` fails there. A way out [hand]: bound the number of the premise by a power of S instead of the code of the formula; for bounded θ that is possible.
- The sets W have to be built again for the evaluation `rep` of S and its codes of formulas.

## 5. One sentence for the pages

"RCA₀ derives from the finite statement on terms that every sentence ∃x θ, θ bounded, that is derivable in the coded Peano arithmetic is true."

Texts: `texts.py` (keys `row`, `short`).
