# I-1 component 5: the B(j) keys under the normalized node encoder, and a nested-init layout that is faithful with the limit-row sources (draft)

2026-12-15 · Claude subagent (lane: II-4 B(j) keys; continues A-R1096). Uncommitted.

A-R1096 asked two things. Is value(E(repeated 0 j)) = B(j)? Does `faithful` survive the B(j) keys?

Answers:
- **No** for j ≥ 1. The value lies strictly above σ = sup B(n).
- **Yes**, faithfulness survives on Frag ∪ {repeated 0 j}.
- But E sends the limit-row sources `source k` (rank ε_{ω^k}) exactly to `siblingCode k`, value B(k). So adding them breaks faithfulness, at the pair (repeated 0 1, source 1).
- One change to the layout of a unit's init (N unchanged) restores faithfulness on all three groups. It also cures A-R1096's finite-init obstruction.

## Lean

| file | lines | sha256 (prefix) |
|---|---|---|
| `lean/LogicUnity/CrossRepo/RnNodeFaithfulB.lean` | 464 | `80ddd7e8f672` |
| `lean/LogicUnity/CrossRepo/RnNodeFaithfulBNest.lean` | 766 | `c5ba30623491` |

How they were checked:
- `lake env lean` under `timeout`, then `lake build` of the two modules (3703 jobs).
- No `sorry`, no `native_decide`.
- Every printed axiom set is `propext`, `Classical.choice`, `Quot.sound`.
- No existing file was edited.

## 1. E on the B(j) keys (`RnNodeFaithfulB.lean`), all PROVED

**Normal form** (`N_repeated`). N(repeated 0 j) = `child nil (pairs (j+1))`: a root over j+1 nested bare units.
- Each unit's init is the previous unit.
- Each unit's limit leaf has gone to its pair target.

**Code** (`relB1`, `relB2`). The points are r, s₀ t₀, s₁ t₁, …, s_j t_j.
- Row two: s_m <₂ t_m.
- Row one: r and every s_m reach all later points; the t_m reach nothing.

**Value** (`sigma_lt_E_repeated`). For j ≥ 1, σ < value(E(repeated 0 j)).
- s₀ reaches the target t_j of a later pair, and t_j is a limit.
- So by `cov_of_pair_reaching_limit`, every sibling diagram is covered with its source fixed at s₀.
- This gives σ ≤ s₀ < t_j.

Consequences:
- `E_repeated_ne_B`: the value is not B(j) for j ≥ 1.
- `E_repeated_zero_value`: for j = 0 the value is B(0) (repeated 0 0 = pEp).
- `E_repeated_le_chain`: the value is ≤ C(j+1, 0), by a covering into the saturated chain code.
- `E_repeated_strictMono`: the values strictly increase in j, by prefix inclusion that misses the top (`value_lt_of_map`).

The exact value is open; it lies in (σ, C(j+1,0)].

**Faithfulness extends** (`faithfulB`, `_le`, `_eq`). On FragB = Frag ∪ {repeated 0 j | j ≥ 1}, rank order equals E-value order.
- Ranks: every Frag rank is below ε₁ ≤ ε_j (`key_rank_lt_repeated`, via `finite_root_lt_repeated`).
- Values: every Frag value is below σ (`key_val_lt_sigma`: serial < A(1) < W(2,0) < B(1) < σ).
- repeated 0 0 = pEp is already in Frag (`repeated_zero_frag`).

**The limit-row sources** (`E_limitRow_value`). N(source k) = `child nil (unit nil (leaves k))`. Its code is literally `siblingCode k`, value B(k).
- So E puts B(k) at rank ε_{ω^k}, the place A-R1082's ε_{ω^n} < B(n) suggests.
- Astra's `RnLimitIterationCode.encode` puts `siblingCode j` at `repeated 0 j`, rank ε_j instead.
- The two assignments disagree.

**Obstruction** (`not_faithful_limitRow`, `not_faithful_pair`). For j, k ≥ 1:
- U.t(repeated 0 j) < U.t(source k);
- but value(E(source k)) = B(k) < σ < value(E(repeated 0 j)).

The exact failing pair is (repeated 0 1, source 1): ranks ε₁ < ε_ω, values above σ against B(1).

## 2. The minimal modification (`RnNodeFaithfulBNest.lean`), all PROVED

**Diagnosis.** `lay (unit i l)` puts the pair s <₂ t first and the init after t, still reached by s.
- An init that contains a unit therefore makes s reach a later pair target.
- That forces values above σ.
- It is the same mechanism as A-R1096's obstruction 1, where an init leaf after t raises the value.

**Change.** `lay' (unit i l)` = s, init, t, limit forest. s reaches all of it and s <₂ t (target given by offset). The init now sits *inside* the pair.
- Child nodes are unchanged, and N is unchanged.
- `E' x := layCode' (lay' (N x))`.

**Invisible where inits are empty.**
- `lay'_conv`, `E'_value_eq`: on `InitFree` terms the relations agree point by point, so the values agree.
- `E'_frag_value`: this covers the normal forms of all of Frag.
- `E'_limitRow_value`: and of every `source k`, which keeps value B(k).

**B(j) keys become nests** (`relN1`, `relN2`, `E'_repeated_pattern`). The code is a root over a depth-(j+1) <₂-nest.
- `eps_le_E'_repeated`: every realization carries a `NestOn`, so ε_j ≤ T(j) ≤ v'(j), using A-R1073's `nestTop_le` and A-R1076's `epsilon_le_nestTop`.
- `E'_repeated_lt_B_one`: the nest lemma inside the B(1)-pair (`value_pair`, `nest_lemma`) gives an explicit realization below that pair's source, so v'(j) < B(1).
- `E'_repeated_strictMono`: v'(j) is strictly increasing in j (inner shift map).

**Faithful** (`faithfulNest`, `_le`, `_eq`). On FragN = Frag ∪ {repeated 0 j | j ≥ 1} ∪ {source k | k ≥ 1}, rank order equals E'-value order. The three groups rise in both orders:
- Frag values are below ε₁ (`W_lt_eps_one`: W(k,n) = ε₀^k + ε₀(ωk+1) + n by A-R1086 + `exact_root`, and `lt_eps_one`).
- Frag values are also below B(1).
- The values v'(j) lie in [ε_j, B(1)).
- source k has value B(k) ≥ B(1).

**Bonus** (`initLeafUnit_cured`). `unit leaf leaf` and pEp both have rank ε₀, and under E' both have value ε₀·(ω+1).
- A-R1096's `E_not_faithful_outside` pair is resolved by the same change.
- The init leaf now lies inside the first pair: the lower bound is `firstTarget_le`, the upper bound is a point inserted after the source of the B(0)-pair.

## Open

- CONJECTURE: E' keeps A-R1096's covering WQO, i.e. EmbL (N x)(N y) ⇒ CodeCovers (E' x)(E' y), as `embL_nodeCovers` does for E.
  - The `unit` rule should map init-inside-pair blockwise.
  - Not attempted. `E_wqo` is proved only for E.
- CONJECTURE (A-R1096, not attempted): EmbL ⇒ covering of E-codes on all of U.
- Exact values: v'(j) against T(j) (the root r ≤₁ t₀ is an extra constraint), and value(E(repeated 0 j)) against σ·(ω+1), ν and C(j+1,0).
- Larger fragments for E': iterated limit rows `repeated k n` (k ≥ 1), and inits that mix leaves and units.
