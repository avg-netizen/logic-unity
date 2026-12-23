# level-example: a normal measure of L_δ[V] from a filter game

23 December 2026, Claude lane. Not audited. Modules `RoadCrossRootMainCoitWeak{Def,Size,,Long}`, `RoadCrossRootMainBenchSumRec`. Grades: [Lean], [hand], [source], [open].

## 1. Weak points

1. **The hypothesis is a game, not a known large cardinal notion**, and it is close to the conclusion: the first player's strategy that is used gives the levels themselves. The work is that V never has to be known in advance.
2. **That the hypothesis is weaker than a measure is not proved here.** For length κ⁺ and 2^κ = κ⁺ it is not weaker: `answers_iff_measure` [Lean]. For lengths below κ⁺ nothing is proved. What a source says is in section 4.
3. **The game must be as long as δ, so longer than κ.** A shorter game is not enough for this proof, see section 5. So no theorem of the form "Ramsey ⇒ …" or "α-Ramsey ⇒ …" was obtained.
4. The only example of the hypothesis in Lean is again a cardinal with a normal measure on all subsets (`answers_of_measure`).
5. Well-founded iterates are proved for δ of uncountable cofinality only. V itself exists for each limit δ.

## 2. The definition [Lean, `CoitWeakDef`]

`Decides G X Y`, for a filter G on Ω, a family X of subsets and a family Y of functions Ω → Ω: G contains the final segments; countably many sets in G have a common element; G decides each set in X; and if f in Y is regressive on a set in G, then f is constant on a set in G.

`Answers Ω δ`: for each strategy that gives, at each step a < δ and from the earlier answers, at most |Ω| sets and at most |Ω| functions, there is an increasing sequence of filters G_a (a < δ) such that G_a decides what is given at step a. So the first player has no winning strategy; the second need not have one. No ultrafilter on all subsets is mentioned.

`Answers.mono` (shorter games are easier), `Answers.iso` (only the order type of Ω counts).

## 3. Theorems [Lean]

| Name | Statement |
|---|---|
| `lev_stage` | L_a[V] = L_a[V_a] for a ≤ δ, where V is the union of the answers and V_a the union of those before a |
| `few_lev`, `sets_small`, `funs_small` | L_a[V] has at most κ elements if a has at most κ elements, κ infinite |
| `exists_play` | δ a limit, its elements of size at most κ, `Answers κ δ`: there is V with `NormalAt V κ δ` |
| `exists_level` | also δ ample and cf δ > ω: the iterates of (L_δ[V], ∈, V) along all well-orders are well-founded |
| `level_iterate` | and the conclusion of `set_iterate` holds for each regular uncountable θ > \|δ\| |
| `exists_ample_cof` | ample ordinals of cofinality ω₁ are cofinal below each regular cardinal above ω₁ |
| **`exists_level_card`** | κ uncountable, `Answers κ δ` for all δ < κ⁺: there are an ample δ with κ < δ < κ⁺ and V with `NormalAt V κ δ`, well-founded iterates along all well-orders, and the iterate along each regular θ > κ is a level (L_E[clubs of θ]) with θ < E |
| `answers_of_measure`, `answers_card` | a normal measure on all subsets gives `Answers κ δ` for all δ |
| `measure_of_answers`, `answers_iff_measure` | 2^κ = κ⁺, κ infinite: `Answers κ κ⁺` iff there is a normal measure on all subsets |

**Proof.** At step a the first player gives the subsets of κ and the functions κ → κ in L_a[V_a]. A set decided at step a is not changed by later answers, since these are proper filters that contain G_a; and a level depends only on which of its elements are in V (`lev_congr`). So L_a[V] = L_a[V_a]. Each set and each function of L_δ[V] is there at a step a < δ, so it is decided. Coherence is automatic, and amenability is not used as a hypothesis. If cf δ > ω, countably many sets in V are in one G_a, and so have a common element; then `siter_wf_of_common` applies.

## 4. Sources read, and how the hypothesis compares

- P. Holy, P. Schlicht, *A hierarchy of Ramsey-like cardinals*, arXiv 1710.10043v1, sections 2, 3, 5 (in part), 8, 10. Definition 3.1: the game of length γ ≤ κ⁺ for κ = κ^{<κ}, in which the first player gives κ-models M_a ≺ H(θ) that contain the earlier play, and the second gives filters that decide P(κ) ∩ M_a; she wins if the union is normal for the union of the models. Definition 3.4: κ has the γ-filter property if the first player has no winning strategy. `Answers` is a variant: families in place of models, countable completeness and normality at each step. **An implication between the two is not proved.**
- Observation 3.5 there: under 2^κ = κ⁺ the κ⁺-filter property holds iff κ is measurable. `answers_iff_measure` is the same for our game.
- Theorem 5.6 there: for regular uncountable α ≤ κ, κ is α-Ramsey iff κ = κ^{<κ} has the α-filter property. This is about lengths up to κ; ours are longer.
- Proposition 8.2 there (Hamkins): from a κ⁺⁺-tall cardinal it is consistent that κ is not measurable and the second player has a winning strategy in the game of length κ⁺. So, if such a cardinal is consistent, **their** property does not imply a measure on κ. For `Answers` the same proof seems to work, but this was not written out.
- V. Gitman, P. Welch, *Ramsey-like cardinals II*, arXiv 1104.4448, section 2 and Lemma 3.5: M-ultrafilters, weak amenability, α-iterability. Not used in the proofs. Sharpe–Welch was not read.
- In the library: `JointPinsCardinalRamsey*` assume a `NormalMeasure`. `ErdosOmega`, `Ineffable`, `Subtle` are partition properties without filters. `I1SilverShiftSupplier` assumes an ω-sequence of ordinals. None gives a filter that decides given sets, so none was used (headers and statements read, not the proofs).

## 5. Why not from a weakly amenable M-ultrafilter: the step that is missing [hand]

Let M be a transitive model of size κ and U a weakly amenable, normal, countably complete M-ultrafilter on κ. If P(κ) ∩ L_ξ[U] ⊆ M, then `NormalAt U κ ξ` holds, by restriction. So it is enough that the least ξ with P(κ) ∩ L_ξ[U] ⊄ M lies above an ample δ > κ. Weak amenability gives the successor step: if L_ξ[U] ∈ M has size κ in M, then U ∩ L_ξ[U] ∈ M, and L_{ξ+1}[U] ∈ M. At a limit ξ all L_η[U] with η < ξ are in M, but the sequence of them is defined with U, and M has replacement only for formulas without U. This is needed at limits ξ of cofinality κ, and there are such ξ below each ample δ > κ. We found no elementary argument for it. Whether it can fail for some U, and whether another V helps, is **[open]** here; nothing is claimed.

The same step limits the game: an answer at step a decides one more level at least, and we know no bound better than that. So a play of length γ gives, by this proof, levels up to about γ, and γ > κ is needed.

## 6. The two short items

- The head and one docstring of `RoadCrossRootMainBenchMixed` are corrected (text only): `front_computable`, `charts_front_level` and `mixedOcc` are proved in later modules.
- **`Recover` for `sums` fails** [Lean, `sums_not_recover`]: between index orders w, w' with an increasing map w → w'. The map `raise` keeps **and reflects** order, sums, "closed" and "x = 1" (`raiseP_facts`), and is not a shift (`raiseP_moves`). Not covered: w, w' without an increasing map; then there is no shift. `mixed-occ/NOTE.md` and the docstrings of `BenchSum` are changed accordingly.

## 7. Proposed text for ROADMAP.md (not edited here; not audited)

Stage 3, "One measure", after the sentence on `set_iterate`:

> The hypotheses of `set_iterate` do not need a measure on all subsets: if κ is uncountable and the first player has no winning strategy in the filter games on κ of the lengths below κ⁺ (`Answers`, a variant of the γ-filter property of Holy and Schlicht), then there are an ample δ between κ and κ⁺ and a V that is a normal measure on κ for L_δ[V], with well-founded iterates along all well-orders (`exists_level_card`). A normal measure on all subsets gives the hypothesis; under 2^κ = κ⁺ the game of length κ⁺ gives such a measure back (`answers_iff_measure`). Open: whether games of length at most κ, or a Ramsey cardinal, are enough.

In the paragraph on `Level.Passes`: "recovery is open" for order and addition becomes "recovery fails (`sums_not_recover`)".
