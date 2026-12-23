# The stages of the iteration are again structures (L_δ[V], ∈, V)

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-1524-claude-opus56-level-stages`. It continues `../successor-step/NOTE.md`. New files only; no module of another lane and not ROADMAP.md was changed.

**Status.** δ is ample, κ < δ, V is a normal measure on κ for the sets and functions in L_δ[V] (`NormalAt V κ δ`). M_I is the iterate of (L_δ[V], ∈, V) along a linear order I. Proved: a well-founded M_I is isomorphic to (L_δ'[V'], ∈, V') with δ' ample and `NormalAt V' κ' δ'`, where κ' is the image of κ. The maps between the stages have the usual properties of an iteration (critical point, same subsets of κ_α). Iterating a stage further is iterating the first structure further, and stages can be compared. **Not proved:** that V ∩ L_δ[V] is determined by κ. There is only a theorem with a strong extra hypothesis (section 6).

Modules, all with the prefix `RoadCrossRootMainCoitStage`: `Move`, `Den`, `Normal`, `Add`, `Maps`, `Comp`; names are in `LogicUnity.CrossRepo.MainCoitPart.Stg` unless said otherwise. Builds: `scratch/build-summary.log` (last build 3725 jobs, exit 0). Audit: `scratch/ax.py` makes the list; 139 declarations, at most `propext`, `Classical.choice`, `Quot.sound`. Kernel replay: `scratch/replay.log`.

## 1. Wrong, empty or missing, first

- **Uniqueness of V ∩ L_δ[V] for one κ is open here.** `agree` assumes that the two maps into the iterates of length θ have the same value at each ordinal below δ. I have no example where this hypothesis is known and the conclusion is not trivial. For V = V' and δ = δ' it is trivially true. For δ < δ' it can fail even if the conclusion is true, since the longer structure has more functions. Section 6 says what is missing.
- **"V_α = V_β on which sets" has a negative answer.** For α < β no set is in both V_α and V_β (`pred_disj`). The two predicates agree exactly on the sets that are in neither. The correct relation goes through the map: y ∈ V_α iff the image of y is in V_β (`pi_big`), iff κ_α is an element of the image of y (`pred_iff`, for y ⊆ κ_α).
- **V and V' differ in one point.** `NormalAt V κ δ` does not say V ⊆ L_δ[V]; sets of V outside L_δ[V] play no role. The predicate V' of a stage is a part of L_δ'[V'] (`stV_lev`). So for the empty order V' is V ∩ L_δ[V], not V.
- **The maps are shown to keep bounded formulas and ∃y φ with φ bounded**, not all formulas.
- **Well-foundedness is a hypothesis.** The statements on the maps ask it for each stage M_a, a ∈ W.
- **The modules `Move` and `Den` contain no new idea.** They repeat the proofs of `CoitLitLos`, `CoitLitLong`, `CoitLitBin`, `CoitLitKap`, `CoitLitSet` for another predicate.

## 2. A stage is a level [Lean, `Move`, `Den`, `Normal`]

The earlier theorem was for I = θ regular and large, where the predicate of M_θ is the club filter. For any I the club filter is replaced by the family that M_I itself takes for large:

`stN`: the sets Y of ordinals such that for some large q in the iterate of the ordinals the set coded by q and Y have the same part below κ'.

**`large_iff'`.** q is large iff its set is in `stN`. *Proof:* largeness depends only on the part below κ. For the constants this is the definition of a measure, and "q and q' have the same elements below κ" is a bounded formula, so Łoś's theorem gives it for the iterate (`big_part`).

So the iterate of the ordinals is the hierarchy over `stN` (`iter_mem`, `iter_big`), for each I along which it is well-ordered. The length δ' is ample (`iter_ample`). V' := the subsets of κ' whose ordinals form a set in `stN` (`stV`).

**`stage_iso`.** M_I ≅ (L_δ'[V'], ∈, V'). The class of the constant a goes to the place of a in the iterate (`col_cst`), κ goes to κ' (`col_kap`), and the class of a function F is in the predicate iff F(s) ∈ V for almost all s (`den_pred`).

**`norI`.** `NormalAt V' κ' δ'`. *Proof:* add one more index l at the end of I. For p ⊆ κ' in M_I: p has the predicate iff κ_l is an element of the image of p (`big_pt`), and each bounded property of κ_l with parameters from M_I gives a set in V' (`pt_set`). Intersection and complement are then clear. The elements of κ_l are the images of the elements of κ' (`seed_elements`); this gives the tail sets, and for a regressive function f the value f(κ_l) is the image of some a < κ', so the fiber of a is in V'. The extra iterate need not be well-founded.

**`MainCoitPart.stage`** (all in one statement). δ ample, `NormalAt V κ δ`, I a linear order, M_I well-founded. Then there are an ample δ' ≥ δ, κ' < δ' and V' with `NormalAt V' κ' δ'` and an isomorphism M_I ≅ (L_δ'[V'], ∈, V') that takes the image of κ to κ'. Such an I is a well-order (`wf_index`).

## 3. Further iteration [Lean, `Add`]

**`stage_add`.** M_I is well-founded, J is a well-order. The iterate of the stage (L_δ'[V'], ∈, V') along J is isomorphic to the iterate of (L_δ[V], ∈, V) along I + J. The isomorphism takes the image of x ∈ M_I in the first to its image in the second, and the point κ_j to κ_j. *Proof:* the structures M_{I + J_a}, with J_a the initial parts of J, satisfy the definition of an iterated ultrapower of the stage (`tail_isIter`, for each linear order in place of J), and `iter_unique` applies.

**`iterOf_add`.** I, J well-orders: N is an iterated ultrapower of the stage of length J iff it is one of (L_δ[V], ∈, V) of length I + J. No well-foundedness of N is needed.

## 4. The maps [Lean, `Maps`]

W is a well-order, all M_a (a ∈ W) are well-founded, N_a = (L_{δ_a}[V_a], ∈, V_a) ≅ M_a, κ_a the image of κ, and π = π_{a,b} : N_a → N_b (`pi`) for a ≤ b. They compose (`pi_trans`). For a < b:

- π keeps bounded formulas (`pi_sat`) and ∃y φ (`pi_sigma`), in both directions; π(κ_a) = κ_b (`pi_kap`).
- **π(x) = x for each element x of κ_a** (`pi_fix`), and **κ_a < κ_b** (`kap_lt`). So κ_a is the critical point. The point of index a in M_b is κ_a itself (`pt_col`).
- κ_b is the least upper bound of the κ_a, a < b, if b is a limit (`kap_lim`).
- **N_a and N_b have the same subsets of κ_a** (`sub_iff`), and π(y) ∩ κ_a = y for such a y (`pi_part`).
- **V_a = {y ⊆ κ_a : y ∈ N_a, κ_a ∈ π(y)}** (`pred_iff`).
- V_a ∩ V_b = ∅ (`pred_disj`): a set in V_a is a subset of κ_a, and a set in V_b meets {x < κ_b : κ_a < x}.

For the inclusion P(κ_a) ∩ N_b ⊆ N_a one needs `trace`: for f ∈ L_δ[V] the set {q ∈ κ : {x < κ : q ∈ f(x)} ∈ V} is in L_δ[V]. The sections lie in one level below δ, so the predicate is used on an element of L_δ[V] only. `low_fix` (elements below κ_a get no new elements) and `low_trace` are inductions on b.

## 5. Comparison of stages [Lean, `Comp`]

θ is regular and uncountable, I is a well-order with |I| < θ. Then I + θ ≅ θ (`theta_absorb`), so **a stage M_I has the same iterated ultrapowers of length θ as (L_δ[V], ∈, V)** (`stage_theta`; no condition on |δ|). If also |δ| < θ, the well-founded ones are isomorphic to (L_E[C_θ], ∈, C_θ) with E ample (`stage_ultrapower`). The bound is on |δ|, not on |δ'|.

**`stage_compare`.** Two structures (δ, κ, V), (δ', κ', V'), a stage of each at I and I', |δ|, |δ'|, |I|, |I'| < θ, N and N' well-founded iterated ultrapowers of the stages of length θ: one of N, N' is isomorphic to an initial part of the other.

## 6. One κ: what follows and what does not

**`agree`** [Lean]. κ is the same, δ ≤ δ', |δ'| < θ, both iterates along θ are well-founded, and the images of each ordinal o < δ in the two iterates are the same ordinal. Then x ∈ V iff x ∈ V' for all x ∈ L_δ[V], and L_a[V] = L_a[V'] for all a ≤ δ. *Proof:* both hierarchies are pulled back from the one over the club filter by the same map.

For a proper class in place of δ one can use ordinals that are fixed by both maps, and define each set from them and from ordinals below κ. An ample δ need not contain such ordinals: the iterate has length θ > δ and all of κ, …, δ may move. [conj] For a general ample δ the uniqueness should need fine structure (a level where a new subset of κ appears is the hull of κ and a finite set of ordinals). I did not find a short proof and do not claim that the statement is true.

## 7. Where ample is used

- For the version with numbers a closed limit δ of closed ordinals is enough: the iterate along I, if well-ordered, has such a length again, and its relation and predicate are those of the hierarchy over `stN` (`stage_limC`). Hypothesis: a measure for the sets of its own hierarchy (`IsMeasure`).
- For the version with sets ampleness is used to give each set of ordinals in L_δ[V] a number below δ (`same_sets`), and so for `normalAt_iff`, the names of sets, separation for functions, and `iter_ample`. Not examined: whether the version with sets holds for closed limits.

## 8. Sources

Nothing new was read for this note. The statements (a stage is again a structure of the same kind, critical points, P(κ_α) ∩ M_α = P(κ_α) ∩ M_β, the factor lemma M_{α+β} = iterate of M_α) are standard facts on iterated ultrapowers; I state them from memory and from the sources listed in `../inner-measure-2/NOTE.md` and `../successor-step/NOTE.md`. Kunen, Gaifman, Jech, Kanamori and Dodd–Jensen were not read, so the remarks in section 6 on the class case and on fine structure are not checked against a source.
