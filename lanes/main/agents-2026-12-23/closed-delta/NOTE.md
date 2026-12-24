# closed-delta: iterated ultrapowers of L_δ[V] for all closed δ

23 December 2026, Claude lane (Opus 5.6). Continues `../direct-products/NOTE.md`, which treats closed δ that are limits of closed ordinals. Row ONE MEASURE (a).
Grades: [Lean] is in a library module, [hand] is argued here only, [open] is not decided. One measure only; nothing on consistency strength.

**Answer to 1: a theorem.** For every closed δ a well-founded iterate is a level L_δ'[V'] with closed δ', and two iterates along the same large θ are comparable. Only ω·δ = δ is used. [Lean]
**Answer to 2: ampleness is not needed.** Stages of stages, their comparison and the agreement theorems hold for ω·δ = δ. [Lean]

## 1. Wrong, weak or missing, first

- **Not shown that ω·δ = δ is necessary.** For limits δ with ω·δ ≠ δ, for example δ = κ + ω or κ + ω², nothing is proved and no example of a failure is known to me. Such δ are not closed. [open]
- **Hypotheses that stay.** The iterate is assumed to be well-founded (proved only for countably complete V: `wf_of_common`, `wf_measure`). `agree` assumes that the two maps into the iterates along θ have the
  same values at the ordinals below δ and δ'; this is not proved here, as it was not for ample δ. The examples start from a normal measure on all subsets of Ω.
- **For δ that is not closed the theorem says only ω·δ' = δ'** for the length of the iterate. For closed δ it says that δ' is closed. For ample δ it does not say here that δ' is ample; `stage` does.
- **Not carried over**: the theorems with numbers for sets (`NormalAt.isMeasure`, `same_sets`; for closed δ they need ample δ if they are to hold for all families, `same_sets_iff`), `measure_unique` (for δ ≥ κ⁺
  `unique_plus` gives uniqueness without a condition on δ), `level_two_kappas`, `condensation`, and Łoś's theorem for all formulas.
- **Much of the text is a copy.** `Los`, `Iter`, `Theta`, `Step`, `Stage`, `Seed`, `Maps`, `Tail`, `Diag` were made by scripts (`scratch/mk*.py`) from `CoitDir*`, `CoitStage*`, `CoitAgree*`, with other lemmas on
  functions under them. The old theorems for closed limits are now special cases (`omc_of_closed`), but the old modules are not changed. New mathematics is in `Ord`, `Name`, `Omega`, `Choice`, `Unif`, `Img`, `Mul`, `Agree`.
- In `Maps`, `Tail`, `Diag` the level of a stage is picked by choice (`stg`); by `stage_iso_eq` δ', κ', V' do not depend on it.
- `scratch/CldLarge.lean` is not in the library: it proves less than `normal_up` and `unique_plus`, which I found only afterwards.
- Not audited by another agent. Not restated from plain definitions.

## 2. The condition on δ

`Omc δ`: 0 < δ and ω·δ = δ. `omc_iff`: this says x + ω^k < δ for all x < δ and k < ω. `omc_of_closed`: closed δ have it. Other δ have it too, for example κ + ω^ω (`omc_near`), which is not closed.
Closed means δ = ω^(ω^a), a > 0; δ is a limit of closed ordinals iff a is a limit. So ω^(ω^(a+1)) was the missing case.

| Step | Before (closed limits) | Now |
|---|---|---|
| choice of functions | names for L_D[V] in L_δ[V], D closed, d < D < δ | each x ∈ L_d[V] is definable over L_e[V], d < e < δ, e a limit, from {L_b[V] : b < d} and a finite set of ordinals below d (`od_all`). Finite sets of ordinals have a least one. There are countably many formulas, and since ω < κ one of them is right almost everywhere (`lg_omega`). So the choice is right almost everywhere, not everywhere (`choice_ae`), and that is enough for Łoś |
| "z is a level", said inside L_δ[V] | truth for L_D[V], D closed | certificates for "y is a definable subset of u", in L_γ[V] with γ = ω·ω·(d+1) < δ (`un_crt`, `crt_sound`, `crt_exists`) |
| δ' is closed | the closed D < δ go to closed D' | the set of the triples ((x, y), b·x + y), x, y < b, is in L_δ[V] (`exists_H`), so j(b)·j(b) ≤ j(b·b) (`image_mul`) |
| agreement | numbers for sets, δ ample | induction on a: L_a[V] = L_a[V'], V and V' agree on it, and the two maps agree on it (`same_of_maps`) |

## 3. The theorems [Lean]

Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitCld…`, namespace `…MainCoitPart.Dir.Cld`. Setting: δ = type(A), κ < δ, V is normal on κ for the sets and functions in L_δ[V] (`NormalAt V κ δ`), functions are
taken from L_δ[V]. If nothing else is said, ω·δ = δ.

**Iterates.**
- `los`: Łoś's theorem for bounded formulas in ∈ and V, along any linear order.
- `image_level`, `image_normal`: V' ⊆ T, T transitive, j : L_δ[V] → T keeps bounded formulas in both directions and each element of T is in some j(x). Then T = L_δ'[V'], ω·δ' = δ', j(κ) = κ' < δ', j(L_b[V]) = L_{j(b)}[V']
  for **each** b < δ, and V' is normal on κ' at δ'.
- `ultrapower_level`: a well-founded iterated ultrapower along a well-order is isomorphic to (L_δ'[V'], ∈, V'), δ' ≥ δ, ω·δ' = δ', V' normal on κ' < δ' at δ'. **`level_closed`: if δ is closed, so is δ'.**
- `ultrapower_theta`: along a regular uncountable θ > |δ| it is isomorphic to (L_δ'[C_θ], ∈, C_θ), δ' > θ, C_θ the subsets of θ that contain a club. **`theta_closed`: with closed δ' for closed δ.**
- **`compare_theta`**: two structures with ω·δ = δ, ω·ε = ε, |δ|, |ε| < θ, and well-founded iterated ultrapowers of length θ of each. One of these is isomorphic to an initial part of the other.
- `exists_closed`: from a normal measure on Ω and an ordinal a: δ > a closed, not a limit of closed ordinals, and V normal on κ = type(Ω) at δ such that along each well-order the iterated ultrapower is well-founded.
  `exists_near`: the same with δ = κ + ω^ω. `exists_at`: the same for each δ > κ with ω·δ = δ.

**Stages.** `Stg hE H I`: the iterate M_I as a level N = (L_δ'[V'], ∈, V') with ω·δ' = δ' and V' normal; there is one if M_I is well-founded (`exists_stage`). `stage_closed`: δ' is closed if δ is.
- **`stage_add`, `iterOf_add`**: for a well-order J the iterate of N along J is the iterate of (L_δ[V], ∈, V) along I + J, with the expected maps and points.
- `stage_theta`: |I| < θ, I a well-order. N and (L_δ[V], ∈, V) have the same iterated ultrapowers of length θ. `stage_ultrapower`, **`stage_compare`**: the comparison of a stage of one structure and a stage of another one.
- `Stages.pi_fix`, `kap_lt`, `kap_lim`, `sub_iff`, `pred_iff`, `pred_disj`: for a < b the elements of κ_a do not move, κ_a < κ_b, N_a and N_b have the same subsets of κ_a, y ∈ V_a iff κ_a is in the image of y (y ⊆ κ_a, y ∈ N_a),
  and V_a, V_b have no common element. `Stages.pred_notin`: V_a ∉ N_b.

**Agreement.**
- `same_of_maps`: j : L_δ[V] → T and j' : L_δ'[V'] → T' keep bounded formulas, V and V' going to one C. If j(o) = j'(o) for all ordinals o < δ, δ', then L_a[V] = L_a[V'] for a ≤ δ, δ', V and V' agree on the common sets, and
  j = j' there. `agree`: the case of the two iterates along θ. κ = κ' is no hypothesis, but it follows from the one on the maps [hand]. It applies to stages too, since they are such structures.
- **`Stages.agree_club`**: θ regular and uncountable, |δ|, |δ'| < θ, all stages below θ of both structures well-founded. For a club of λ < θ: κ_λ = λ = κ'_λ, V_λ and V'_λ agree on the common sets, and the levels are the same
  up to the shorter length.

## 4. What is covered, and what stays open in part (a)

Covered are all δ > κ with ω·δ = δ: all closed δ, limits of closed ordinals or not, and also many δ that are not closed, such as κ + ω^ω. For these δ a well-founded iterate, with functions in L_δ[V], is a level of
the same kind; two iterates along a regular θ > |δ|, |δ'| are comparable; a stage of a stage is a stage; and the agreement theorems hold. For closed δ all lengths stay closed. So no step of the comparison needs an epsilon number; it is
needed only if sets are to be replaced by ordinals for all families. Open in part (a) are: limits δ with ω·δ ≠ δ, which are not closed; for which δ < κ⁺ the measure on one κ is unique (not for all, `disagree_measure`); two different κ
for δ that are not large; condensation for δ that are not ample; whether Łoś's theorem for all formulas ever fails at a cardinal δ. Well-foundedness of the iterates is a hypothesis everywhere.

## 5. Checks

- Official build of the 19 modules: `scratch/build-summary.log`. `scratch/Ax.lean`: at most propext, Classical.choice, Quot.sound for the main theorems. No `sorry`, no `native_decide`, no new axioms.
- No existing module is changed.

## 6. Suggested text for ROADMAP.md (row ONE MEASURE)

Old: "Missing: closed δ that are not such limits; stages of stages and agreement for δ that are not ample; for which δ < κ⁺"
New: "The same holds for every closed δ, with closed lengths of the iterates, and for every δ > κ with ω·δ = δ (`level_closed`, `theta_closed`, `ultrapower_level`, `compare_theta` in `RoadCrossRootMainCoitCld…`); so do stages of stages
(`stage_add`, `stage_compare`) and the agreement of stages (`agree`, `agree_club`), so ample δ are not needed there (`lanes/main/agents-2026-12-23/closed-delta/NOTE.md`; not audited). Missing: limits δ with ω·δ ≠ δ, which are not closed; for
which δ < κ⁺"

Old (last cell): "(a) the theorem for all sets and all lengths, or a reason why it stops at ample ones;"
New: "(a) limits δ with ω·δ ≠ δ, or a reason why the theorem stops there;"
