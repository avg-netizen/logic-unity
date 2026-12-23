# condensation: L_δ[V] for one measure, subsets of levels, singular δ, short δ

Date 2026-12-23. Lane `condensation`. Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitCond{Num,Rec,Col,Elem,Unif,Uniq}.lean`, namespace `MainCoitPart` (the last one in
`MainCoitPart.Stg`). κ = place c, δ = typeLT A, M = (L_δ[V], ∈, V). "Ample" is the closure condition on δ of the earlier modules; every uncountable cardinal has it.
"V normal at δ" is `NormalAt V κ δ`: a normal measure on κ for the sets and functions in L_δ[V].

## Weak points and what is open

1. **δ < κ⁺ is not solved.** For V, V' that are normal at such a δ only there is no uniqueness theorem and no counterexample here, only a conditional statement (section 4).
2. In `same_of_gen` the hypotheses on generators (`Gen`) are not checked for any concrete δ, and "the same height of the stage a" is a hypothesis, not a result.
3. The exact condition for Łoś's theorem (`unif_iff`) needs `Acc V δ`. It is proved for cardinals δ > κ only. For an ample δ without `Acc` only one direction is known (`cofK_not_unif`).
4. That a cardinal δ with cof δ = cof κ can have a cofinal function κ → δ that is definable over M is not proved here. So `card_unif_iff` is an exact condition, but no cardinal δ is shown to fail it.
   The failing δ of `full-elementary` (`supC κ`) is not a cardinal.
5. The counting result is about subsets of κ and larger ordinals. Subsets of ordinals below κ (GCH below κ) are not treated; that needs iterations.
6. In `condensation` δ has to be ample and κ < δ. Other limit δ are not treated. Consequences 2 are not derived from it: they come from the numbering of the earlier modules, which gives them without a hull.
7. Unlike an iterability theorem, `same_of_gen` has the well-foundedness of all stages below θ as a hypothesis. For δ < κ⁺ it does not follow from normality at δ in this library.

## 1. Condensation [Lean]

`condensation`: V has only subsets of κ as elements, δ is ample, κ < δ, X ⊆ L_δ[V], every ordinal ≤ κ is in X, and X has a witness for each true ∃y φ with φ bounded in ∈, V and parameters in X
(`Sub1`). Then the Mostowski collapse of X is L_d[V] for a limit d with κ < d ≤ δ, with the **same** V. The collapse is an isomorphism for ∈ and V. It moves no subset of κ, and no element of a
transitive part of X.

- `sub1_iff`: the condition on X is the same as: X and L_δ[V] agree on all bounded formulas and on all ∃y φ, with parameters in X. Full elementarity is not needed.
- `exists_levF`: the sentence that recognises the levels: one bounded formula Θ(y, d, κ, w), the same for all V and κ. If it is true, y ∈ L_d[V] and w is a certificate; below an ample δ every y has one.
- Where V stays V: elements of V are subsets of κ and κ ⊆ X, so they do not move (`mos_big`). No measure is used.

## 2. Subsets of κ [Lean]

Hypotheses: elements of V are subsets of κ, κ infinite. No measure is used.

- `small_kap`: every subset of κ in any L_E[V] is in L_d[V] for some d < κ⁺. `small_ord`, `small_part`: the same for subsets of β and of L_β[V], β ≥ κ, with |β|⁺.
- `small_count`: at most |β|⁺ subsets of L_β[V] in all levels together, for β ≥ κ.
- `acc_card`: for every cardinal δ > κ, singular or not: a part of a level below δ that is definable over L_δ[V] is an element of L_δ[V] (`Acc`).

## 3. Elementary maps for singular δ [Lean]

`CofK`: some nondecreasing function κ → δ with unbounded values is definable over M with parameters.

- `unif_iff`: if `Acc V δ`, then for every linear order I ≠ ∅: witnesses can be chosen almost everywhere by functions in M (`Unif`, which is equivalent to Łoś's theorem for all formulas) **iff not** `CofK`.
- `card_unif_iff`: so for every cardinal δ > κ. `CofK.cof`: `CofK` implies cof δ = cof κ.
- `card_los`, `card_map`, `card_cst`, `card_pi`: **for every cardinal δ > κ with cof δ ≠ cof κ** Łoś's theorem holds for all formulas, and the maps between the iterates, from M into them, and between the
  well-founded stages are elementary for all formulas. This confirms the [hand] remark of `full-elementary/NOTE.md`, and the cofinality is the outer one. Regular δ is the case known before.
- Correction to that remark: it says "whose cofinality is not κ". If κ is singular outside, the condition that is proved is cof δ ≠ cof κ.
- cof δ = cof κ is not enough for failure as far as this shows; the function has to be definable over M.
- Proof: `core_bound` (definable functions κⁿ → δ are bounded almost everywhere; one case uses `low_const`: a function with values below a fixed element of κ is constant almost everywhere),
  then `core_witness` for the level of the first witness, by Θ, then `choose_acc`, where `Acc` puts the relation into M.

## 4. Uniqueness and short δ

- `normal_up` [Lean]: V normal at κ⁺ (κ infinite) is normal at all levels. `unique_plus` [Lean]: so if V and V' are normal at κ⁺ for the same κ, then L_d[V] = L_d[V'] for all d, and V, V' agree there.
  This includes all d < κ⁺. It improves the bound (2^θ)⁺ of `measure_unique_explicit` to κ⁺, for δ = δ'.
- `same_of_gen` [Lean], δ and δ' ample, of any size, the same κ, all stages below θ well-founded, a a common closure point. If (a) the stages a have the same height, (b) M and M' are generated by κ ∪ {κ} and
  elements p_k, p'_k (each element is the only solution of some ∃w φ, φ bounded), and (c) p_k and p'_k have the same image in the stage a, then δ = δ', L_δ[V] = L_δ'[V'] and V, V' agree there.
  `same_of_gen_kap`: without p, (c) is empty.
- **What is missing for V normal at δ < κ⁺ only:** (a), (b) and above all (c). The proof for long δ takes ordinals that both maps fix; there are not enough of them if |δ| ≤ κ. `subsets_compare` (lane `two-kappas`)
  only gives that the subsets of κ are comparable.
- [conj] With well-founded iterates uniqueness holds at such δ too. In fine structure (c) is the statement that the standard parameter goes to the standard parameter, which uses solidity (Steel, below).
  This has not been carried over. The levels used here are not the ones of that theory; Steel notes that already (J^μ_{κ+1}, ∈, μ) is not 1-sound.
- Without well-founded iterates nothing is said. A counterexample with two iterates and the same κ was not found.

## Sources, and what I read of them

- Jech, *Set Theory*, 3rd ed., public copies of chapters 13 and 19. Read: Lemma 13.17 with the remark that Σ₁-elementary is enough, Theorem 13.22, Lemmas 13.23 and 13.24 (pp. 192–193); Lemma 19.2, and the remark
  before Lemma 19.16 with that lemma (pp. 339, 348–349).
- Lemma 13.24 says that the collapse of M ≺ (L_δ[A], ∈, A ∩ L_δ[A]) is some L_γ[A]. [hand] As it is printed there is no condition on A, and one is needed: for A = {ω₁ + n : n ∈ a} with a ⊆ ω not in L and M countable
  the collapse has a, but L_γ[A] = L_γ for countable γ. Lemma 19.2 has the condition: A ⊆ P(ω_α) and ω_α ⊆ M. `condensation` is this form, with κ for ω_α, for ∃y φ only, and with V as a predicate that need not be in the level.
- Steel, *An Outline of Inner Model Theory*: Definitions 2.15–2.17, the remark on J^μ_{κ+1} (p. 18), Lemma 2.23 (p. 20), and the start of section 5 (pp. 42–45). Proofs not checked.
- Not read: Kunen 1970, Dodd–Jensen, Kanamori, Silver.

## Checks

Six modules, five official builds, the last with 3753 jobs, all EXIT 0 (`scratch/build-summary.log`). Axioms: 75 declarations, only propext, Classical.choice, Quot.sound (`scratch/axiom-summary.log`).
Kernel replay: see `scratch/replay-summary.log`. No `sorry`, no `native_decide`.

## Suggested text for ROADMAP.md

Condensation, one measure [Lean, not audited]. If X ⊆ L_δ[V] is elementary for the formulas ∃y φ with φ bounded in ∈ and V, δ ample, and all ordinals ≤ κ are in X, the collapse of X is L_d[V] with the same V and does not move subsets
of κ (`condensation`). Every subset of κ in L[V] is in L_d[V] for some d < κ⁺ (`small_kap`). For a cardinal δ > κ Łoś's theorem holds for all formulas iff no nondecreasing unbounded function κ → δ is definable over
L_δ[V] (`card_unif_iff`), so whenever cof δ ≠ cof κ, and then all maps are elementary (`card_pi`). Normality at κ⁺ is enough for normality at all levels and for uniqueness (`normal_up`, `unique_plus`).
Open: V normal only at some δ < κ⁺; `same_of_gen` says what would be enough.
