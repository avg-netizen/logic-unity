# low-all: parts of a level and two critical points, for every limit δ

23 and 24 December 2026, Claude lane (Opus 5.6). Continues `../low-delta/NOTE.md` and `../all-lengths/NOTE.md`. Row ONE MEASURE (a).
Grades: [Lean] is in a library module, [hand] is argued here only, [open] is not decided. One measure in each structure; nothing on consistency strength; no claim of novelty.

**Answer: yes, all three theorems hold for every limit δ, and no step fails.** `condensation_low`: every limit δ, also δ = ω. `condensation_normal`: every limit δ > κ, for example κ + ω. `level_two_plus`: every limit δ ≥ κ⁺ of L[V],
for example κ⁺ + ω, and every ordinal δ' ≥ κ'⁺ of L[V']. All three are restated from the plain definitions and proved. [Lean]

## 1. Weak or missing, first

- **Two critical points: κ and κ' are still assumed to be of the form ω^(ω^a), a > 0.** Every uncountable cardinal is. I did not derive this from normality, and did not try it in Lean. [open here]
- **Two critical points: the bounds κ⁺ of L[V] and κ'⁺ of L[V'] stay.** For shorter δ' the statement fails for some lengths (`short_fails`, `low-delta`). A short first level against a long second one is not treated. [open]
- **Condensation with a normal measure: when is it the same measure?** Decided if all ordinals below κ are in X (the same) and if κ' < κ (another one). If κ' = κ and some ordinals below κ are not in X, it is decided
  only for closed κ and d ≥ κ⁺ of L[V'], δ ≥ κ⁺ of L[V] (`same_long`). [open otherwise]
- **The length d is known only roughly**: d ≤ δ is a limit; δ = κ + ω gives d = κ' + ω; ω·δ = δ gives ω·d = d.
- `level_two_plus` says nothing on how the two levels compare above the shorter one, and the bound (2^|κ'|)⁺ on the number of stages is not claimed to be best.
- **Two modules are mostly copies.** `CoitLalLen` and `CoitLalBoth` were made by a script from `CoitLowLen`, `CoitLowTwo`, `CoitLowBoth`; in the proofs one step changed (`sfun_of` in `jm_onto`). New mathematics is in `CoitLalFull`, `CoitLalCond` (δ = ω)
  and in `condensation_normal`, `cond_kap_omega` of `CoitLalNormal`. The old modules are not changed; `level_two_plus` still uses `two_plus` of `CoitLowTwo`.
- Not audited by another agent.

## 2. Where ω·δ = δ was used, and what replaces it

| Step | Before | Now |
|---|---|---|
| one bounded formula Θ(z, Y, B) that says "z is a level" | witnesses in levels at limits of limits below δ; for δ = κ + ω there are none above κ | `Lv`: Y is a set of levels, and for w ∈ q in Y there are a set A of assignments (sets of pairs) and a family F of subsets of A that has the basic relations and is closed under "not both" and "for some value" (`Fu`) |
| the witnesses are in L_δ[V] | recursion | for ω < δ the family of all truth sets over E ∈ L_a[V] is in one L_b[V], b < δ (`truth_family`, from `cert_unif`); Y from `exists_Y` |
| Θ implies "level", for every class V | induction on formulas inside the certificate | F contains the truth set of each formula, so q has each definable subset of w (`fu_sound`), then `levels_of` |
| δ = ω | not covered | L_ω[W] is the set of hereditarily finite sets for every W; a collapse that has ∅ and x ∪ {y} is all of it |
| V' is normal on κ' | the measure at a limit level D < δ was moved to the collapse | there may be no limit between κ and δ. The conditions of normality are moved themselves, for two sets B ∈ B' in X: the sets asked for by B are in B' (`Ale.Nrm`) |
| κ_a does not depend on the length | names for ω·δ = δ | names for limits (`CoitAle…`) |

## 3. The theorems from plain definitions [Lean]

`RoadCrossRootMainPlainLal` has definitions and statements only and imports `PlainAle`. New notions: `HasWitnesses V δ X φ`, and `succL V κ`, which is κ⁺ of L[V] (the same definition as `plusL`, `succL_eq`). Proofs in `RoadCrossRootMainPlainLalProof`.

- **`limit_condensation`**: there is a finite list F of bounded formulas such that for each limit δ, each class V and each X ⊆ L_δ[V] with witnesses in X for the formulas of F, (X, ∈, V) ≅ L_d[V'], d ≤ δ a limit, V' the image of
  V ∩ X. The isomorphism fixes each transitive part of X.
- **`limit_condensation_same`**: δ > κ a limit, V any family of subsets of κ, X contains all ξ ≤ κ and has witnesses for all bounded formulas. Then (X, ∈, V) ≅ L_d[V], the same V, κ < d ≤ δ.
  This is `Condensation` of `PlainMore` without ω^δ = δ (`condensation_of_limit`).
- **`limit_condensation_normal`**: δ > κ a limit, V normal on κ for L_δ[V], X ⊆ L_δ[V] has witnesses for all bounded formulas. Then κ ∈ X and (X, ∈, V) ≅ L_d[V'], d ≤ δ a limit, V' normal on κ' ≤ κ for this level, κ goes to κ'.
  If all ordinals below κ are in X: κ' = κ and the same measure and levels up to d. If κ' < κ: the set κ' is in V' and not in V.
- `limit_kappa_moves`: κ uncountable; each countable part of L_δ[V] is contained in such an X with κ' < κ.
- `limit_iterations_exist`: iterations (with all maps) of L_δ[V] exist along each linear order, δ a limit. So the next statement is about something.
- **`limit_two_kappas`**: κ = ω^(ω^a) ≤ κ' = ω^(ω^a'), a, a' > 0; V normal on κ for L_δ[V], δ ≥ κ⁺ of L[V] a limit; V' normal on κ' for L_δ'[V'], δ' > κ', δ' ≥ κ'⁺ of L[V']; D an iteration of L_δ[V] along θ = (2^|κ'|)⁺.
  Then all structures of D are well-founded (a conclusion, not a hypothesis), and one of them is isomorphic to a level L_d[U], κ goes to κ', U is normal on κ', U and V' agree on the sets in both levels, L_e[U] = L_e[V'] for e ≤ d, δ'.

Library forms: `MainCoitPart.Lal.condensation_all`, `condensation_normal`, `cond_kap_omega`, `same_iff`, `same_long`, `small_part`; `MainCoitPart.Dir.Ale.Low.kp_le`, `kp_same`, `subsets_compare`, `level_two_plus`.
`kp_same`: for closed κ and limits δ ≥ δ' ≥ κ⁺ of L[V], the images κ_I and the measures of the iterates of L_δ[V] and L_δ'[V] are the same on the common sets.

## 4. Changes in the table of `../all-lengths/NOTE.md`

- Two critical points: δ any limit ≥ κ⁺ of L[V], δ' any ordinal ≥ κ'⁺ of L[V'] (`limit_two_kappas`). Missing: κ, κ' not of the form ω^(ω^a); a short first level against a long second one; for a short second one it fails.
- Collapse of a part: every limit δ (`limit_condensation`, `limit_condensation_normal`). Missing: the same V if κ' = κ, κ not contained in the part, d < κ⁺ of L[V'].

## 5. Checks

- Official build of the seven modules: 3883 jobs, exit 0 (`scratch/build-summary.log`). No `sorry`, no `native_decide`, no new axioms. `scratch/Axioms.lean`: 20 theorems, each only propext, Classical.choice, Quot.sound (`scratch/Axioms.log`).
- Kernel replay of the seven modules: exit 0 for all (`scratch/replay1.log`).
- Step 0 (corrections 10 to 13 and three wrong comments): official build of the changed modules and all that import them, 3895 jobs, exit 0 (`scratch/build-summary.log`); kernel replay of the 34 rebuilt modules: exit 0 for all (`scratch/replay0.log`);
  name check of the stage 3 page: exit 0 (`../roadmap-short/scratch/Names.log`).

## 6. Suggested text for ROADMAP.md

Row ONE MEASURE (a), second cell. Old: "For ω·δ = δ also collapses, and two critical points κ ≤ κ′ at long enough lengths [Lean, not audited, with hypotheses, N:low-delta]."
New: "For all limits δ also collapses, and two critical points κ ≤ κ′ at long enough lengths [Lean, not audited, with hypotheses, N:low-all]."

## 7. Suggested text for ROADMAP-DETAILS.md

Replace the paragraph "Collapses and two critical points without large δ" up to and without the sentence on `short_fails`:

"**Collapses and two critical points for every limit δ:** each X ⊆ L_δ[V] with witnesses for one fixed finite list of bounded formulas is isomorphic to a level L_d[V'], V' the image of V ∩ X (`limit_condensation`; δ any limit, V any class).
If V is a family of subsets of κ and X contains all ordinals ≤ κ, it is the same V (`limit_condensation_same`; the condition ω^δ = δ of `Condensation` is not needed). If V is normal on κ < δ and X has witnesses for all bounded formulas,
V' is normal on some κ' ≤ κ, also if κ is not a subset of X; it is the same measure if κ ⊆ X and never if κ' < κ (`limit_condensation_normal`). For κ ≤ κ' of the form ω^(ω^a), a > 0, a limit δ ≥ κ⁺ of L[V] and δ' ≥ κ'⁺ of L[V'],
the iteration of L_δ[V] of length (2^|κ'|)⁺ is well-founded at all stages, and at some stage κ goes to κ', the measure is V' on the common sets, and the shorter of the two levels is an initial part of the longer (`limit_two_kappas`)
[Lean, plain statements in `RoadCrossRootMainPlainLal`, not audited; `lanes/main/agents-2026-12-23/low-all/NOTE.md`]."

## 8. Suggested text for the stage 3 page (`lanes/main/stage-3/EXPOSITION.md`, not changed for this)

- Condensation: "Let ω^δ = δ > κ" can be "Let δ > κ be a limit" [`PlainMeas.limit_condensation_same`†]; "If V is normal at δ and ω·δ = δ" can be "If V is normal at the limit δ" [`PlainMeas.limit_condensation_normal`†].
- Comparison: "lengths δ = ω·δ ≥ κ⁺ and δ′ = ω·δ′ ≥ κ′⁺ are enough" can be "a limit δ ≥ κ⁺ and any δ′ ≥ κ′⁺ are enough" [`PlainMeas.limit_two_kappas`†].
