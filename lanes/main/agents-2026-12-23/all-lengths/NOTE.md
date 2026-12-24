# all-lengths: iterated ultrapowers of L_δ[V] for every limit δ

23 December 2026, Claude lane (Opus 5.6). Continues `../closed-delta/NOTE.md`. Row ONE MEASURE (a).
Grades: [Lean] is in a library module, [hand] is argued here only, [open] is not decided. One measure only; nothing on consistency strength; no claim of novelty.

**Answer for δ = κ + ω: a theorem.** A well-founded iterate of L_{κ+ω}[V], with functions in L_{κ+ω}[V], is a level L_{κ'+ω}[V'], and the one of length θ is L_{θ+ω}[C_θ]. [Lean]
**Answer for all lengths: the same holds for every limit δ > κ.** The condition ω·δ = δ is not needed, for iterates, comparison, stages of stages or agreement. No step fails for the levels L_δ[V] as we define them, so the
J-levels are not needed. For successors δ no structure is the ultrapower of L_δ[V] with functions in L_δ[V], 0 < κ < δ. [Lean]

## 1. Weak or missing, first

- **Well-foundedness stays a hypothesis.** It is proved only if V is a normal measure on all subsets of κ (`limit_iterates_wf`).
- **Łoś's theorem is for bounded formulas only** (`los`). For all formulas nothing new is said here (lane `card-los`).
- **The length δ' is known only roughly.** Proved: δ' is a limit, δ' ≥ δ; δ = κ + ω gives δ' = κ' + ω; δ = ω^(ω^a), a > 0, gives δ' of this form. That δ = κ + ω² gives κ' + ω², or that ω·δ' ≠ δ' if ω·δ ≠ δ, is not proved here.
- **`agree` keeps its hypothesis** that the two maps into the iterates of length θ have the same values at the ordinals below δ and δ'. `agree_club` does not have it.
- **Not carried over to limits with ω·δ ≠ δ**: collapses of parts (`condensation_low`, `condensation_normal`) and two critical points at lengths ≥ κ⁺ (`level_two_plus`). Done since then for all limits: `../low-all/NOTE.md`; section 4 there corrects the last two rows of the table below.
- **Much of the text is a copy.** `Name`, `Los`, `Iter`, `Theta`, `Step`, `Stage`, `Seed`, `Maps`, `Tail`, `Agree`, `Diag` were made by scripts (`scratch/mk*.py`) from the `CoitCld*` modules, parts of `Rel`, `Dir`, `Omega`, `Choice` too.
  New mathematics is in `Base`, `Tru`, `Cert`, `Img`, and the names in `Choice`. The theorems for ω·δ = δ on existence, well-foundedness, comparison, stages of stages and agreement are special cases now.
  `ultrapower_level`, `ultrapower_theta` and `theta_closed` are not: the old ones also give ω·δ' = δ', or δ' closed. The old modules are not changed and still needed.
- `closed_ultrapower_level` is proved from the old module `CoitCldMain`, not from the new ones.
- Not audited by another agent.

## 2. Why ω·δ = δ is not needed

In L_δ[V], δ a limit, sets are closed under pairs, but not under recursions of length ω. The earlier proof coded assignments as nested sequences and so needed ω more levels for truth in L_e[V]. Three changes:

| Step | Before (ω·δ = δ) | Now (δ a limit) |
|---|---|---|
| truth in E ∈ L_a[V] | sequences of every finite length, up to L_{a+ω}[V] | an assignment is a set of pairs (i, x), so its rank does not grow with the formula. One b < δ has all assignments and a partial truth relation for every formula, for all E ∈ L_a[V] (`cert_unif`) |
| "y is a definable subset of E" | certificates in L_γ[V], γ = ω·ω·(d+1) | certificates in one L_b[V], b < δ (`crt_sound`, `crt_at`, `crt_unif`) |
| {L_β[V] : β < d} ∈ L_δ[V] | recursion below γ | induction on d: for a limit d the set is defined over L_d[V] by the certificates, so it is in L_δ[V] for each limit δ > d (`exists_Y`) |
| functions of L_δ[V] | formulas over limits b < δ | `Bq`, `BF`: a relation that has, for each a < δ, one bounded formula for L_a[V] with parameters in some L_b[V], b < δ |

The rest is as in `closed-delta`: names from finite sets of ordinals (`od_all`), one formula almost everywhere since ω < κ (`lg_omega`), choice almost everywhere (`choice_ae`), Łoś.

## 3. The theorems from plain definitions [Lean]

`RoadCrossRootMainPlainAle` has definitions and statements only; it uses the definitions of `PlainMeas` and `PlainMore`, and adds one, `IsClub θ C` (C is closed and unbounded in θ). Proofs in `RoadCrossRootMainPlainAleProof`.
δ is any limit, V is a normal measure on κ for L_δ[V] (`NormalFor V κ δ`), K is κ as an element of L_δ[V].

- `limit_iterates_exist`: iterates exist along each linear order. `limit_iterates_wf`: they are well-founded along well-orders if V is normal for all sets and functions.
- **`limit_ultrapower_level`** (hypothesis: the iterate N is well-founded): N ≅ L_δ'[V'], δ' ≥ δ a limit, V' normal on κ' < δ' for this level, κ goes to κ'; if δ = κ + ω then δ' = κ' + ω.
- `closed_ultrapower_level` (N well-founded): if δ = ω^(ω^a), a > 0, then δ' has this form too. This is `level_closed`.
- `limit_ultrapower_theta` (N well-founded, θ > δ regular, uncountable, length θ): N ≅ L_δ'[C_θ], C_θ the subsets of θ that contain a club, normal on θ for this level, κ goes to θ; if δ = κ + ω then δ' = θ + ω.
- **`limit_compare_theta`** (N, N' well-founded, of length θ > δ, δ'): one of N, N' is isomorphic to an initial part of the other.
- **`limit_agree_club`** (all structures of the two iterations along θ are well-founded): there is a club C ⊆ θ such that for α ∈ C the structures at place α are L_d[U], L_d'[U'], κ and κ' both go to α, U and U' are normal
  on α for these levels and agree on the sets in both, and L_e[U] = L_e[U'] for e ≤ d, d'.
- **`succ_no_ultrapower`**: δ = d + 1, 0 < κ < δ. No structure is the ultrapower of L_δ[V] with functions in L_δ[V], for any V: the constant function with value d is missing.
- `compareTheta_of_limit`, `iterates_exist_of_limit`, `iterates_wf_of_limit`: the new statements contain the ones of `PlainMore` for δ = ω^(ω^a), a a limit.

Library forms, namespace `…MainCoitPart.Dir.Ale`: `ultrapower_level`, `ultrapower_theta`, `compare_theta`, `stage_add`, `iterOf_add`, `stage_theta`, `stage_compare`, `same_of_maps`, `agree`, `Stages.agree_club`, `Stages.pred_notin`,
`wf_measure`, each for limits δ. `image_level`: a transitive image T of L_δ[V] under a cofinal map that keeps bounded formulas is a level L_δ'[V'].

## 4. ONE MEASURE (a) in one table

"Limit" means every limit δ > κ. Names without a folder are from this lane. wf: well-foundedness of the iterates named is a hypothesis.

| Statement | δ | Name | Missing |
|---|---|---|---|
| iterates exist | limit | `limit_iterates_exist` | nothing; for successors there are none (`succ_no_ultrapower`) |
| iterates are well-founded | limit, V normal on all subsets of κ | `limit_iterates_wf` | a criterion for other V |
| Łoś, bounded formulas | limit | `los` | nothing |
| Łoś, all formulas | cardinals δ with cof δ ≠ cof κ; fails at some cardinals | `card_los`, `inner_fails` (`cond`, `card-los`) | a criterion at the other cardinals (lane `card-los`) |
| a wf iterate is a level | limit | `limit_ultrapower_level` | the exact δ', except for κ + ω |
| closed lengths stay closed | ω^(ω^a), a > 0 | `closed_ultrapower_level` | nothing |
| iterate of length θ is L_δ'[C_θ], wf | limit, δ < θ | `limit_ultrapower_theta` | nothing |
| comparison at length θ, wf | limits δ, δ' < θ | `limit_compare_theta` | nothing |
| a stage of a stage is a stage; comparison of stages, wf | limit | `stage_add`, `stage_compare` | plain statements |
| agreement at a club of stages, wf | limits δ, δ' < θ | `limit_agree_club` | nothing |
| agreement of V and V' themselves, wf | limits δ, δ' | `agree` | assumes that the maps have the same values at ordinals |
| one κ: the same levels and the same measure | normal at κ⁺; then all lengths | `one_measure_plus` (`PlainMore`) | which δ < κ⁺; it fails for some (`disagree_measure`, `disagree_at_plus`) |
| two critical points κ ≤ κ', both closed: the second level is a stage of the first, up to length | δ any limit ≥ κ⁺ of L[V], δ' any ordinal ≥ κ'⁺ of L[V'] | `limit_two_kappas` (`low-all`); `two_kappas` (`close-a`) without the hypothesis "closed" | a short first level against a long second one if κ < κ' (for κ = κ' it fails, `short_same_kappa`); for a short second one it fails (`short_fails`) |
| a part with witnesses collapses to a level | every limit δ | `limit_condensation`, `limit_condensation_normal` (`low-all`) | the same V if κ' = κ, κ not contained in the part, d < κ⁺ of L[V'] (one case: `large_part`, `close-a`) |

## 5. Checks

- Official build of all 21 modules through `tools/build.sh`: 3832 jobs, exit 0 (`scratch/build-summary.log`). No `sorry`, no `native_decide`, no new axioms. No existing module is changed.
- `scratch/Audit.lean`: 43 theorems, each at most propext, Classical.choice, Quot.sound (`scratch/audit.out`).
- Kernel replay (leanchecker) of the 19 modules `CoitCld*` of `closed-delta`: exit 0 for all (`scratch/replay.log`). The 21 new modules: exit 0 for all, after the last build (`scratch/replay2.log`).

## 6. Suggested text for ROADMAP.md

Stage 3, second cell. Old: "If ω·δ = δ > κ, well-founded iterates are levels again, and two of the same length θ, θ regular and above |δ| and |δ′|, are comparable [Lean, second reader N:audit-movers, N:closed-delta]."
New: "For every limit δ > κ, well-founded iterates of L_δ[V] are levels again, and two of the same length θ, θ regular, uncountable and above δ and δ′, are comparable [Lean, N:all-lengths, not audited; for ω·δ = δ second reader N:audit-movers].
For successors δ there is no ultrapower with functions in L_δ[V]." Last cell: remove "Limits δ with ω·δ ≠ δ;".

Row ONE MEASURE (a), second cell. Old: "Proved if ω·δ = δ (stage 3). For these δ also collapses, and two critical points"
New: "Proved for all limits δ (stage 3), with stages of stages and agreement at a club of stages; table in N:all-lengths. For ω·δ = δ also collapses, and two critical points". Last cell. Old: "the theorem for limits δ with ω·δ ≠ δ, or a reason
why it stops there, and the points of the list". New: "the points of the list".

List under it. Old: "limits δ with ω·δ ≠ δ (lane `all-lengths`);" New: "collapses, and two critical points at lengths ≥ κ⁺, for limits δ with ω·δ ≠ δ (N:all-lengths);"
