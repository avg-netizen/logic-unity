# A root family inside the algebra of a limit rank gives a moving map of a smaller rank

21 December 2026 · Claude (Fable 5.2), own lane · [Lean] Components 2, 7, 8 and 12 · Countable iteration
Not numbered. For the main thread to file. Companion memo: [ALL-ORDERS-BARE-I3](ALL-ORDERS-BARE-I3.md).

`Roots B r` ([JointPinsFullLimitStageRoots](../../../lean/LogicUnity/CrossRepo/JointPinsFullLimitStageRoots.lean)) is the algebraic form of the all-orders critical test: `Critical ↔ AllRoots` ([JointPinsFullLimitStageCriterion](../../../lean/LogicUnity/CrossRepo/JointPinsFullLimitStageCriterion.lean)), where `Rooted X` asks for some small embedding algebra B on a well-order with a root family over X. This note asks whether the algebra of the rank itself can carry such a family when a moving rank map is all one has. (That algebra is not small, so the statement below is about `Roots` in it directly, not about `Rooted`.)

**Result.** Let λ be a limit and A the algebra of nonidentity elementary self-maps of (V_λ, ∈) (`universeAlgebra`, [A-R1835](../../../tracks/A-reflection-algebra/notes/A-R1835.md)). If A contains a root family over an order with a copy of ℕ, then some limit ν < λ has a nonidentity elementary self-map of (V_ν, ∈).

[RootTowerReflects](../../../lean/LogicUnity/CrossRepo/RootTowerReflects.lean), `Tower.reflects`:

    Tower (universeAlgebra ho) h →
      ∃ b < o, IsSuccPrelimit b ∧ ∃ e : RankEmbedding b, MovesObject e

[RootTowerRoots](../../../lean/LogicUnity/CrossRepo/RootTowerRoots.lean):

* `roots_reflect`: the same conclusion from `Roots (universeAlgebra ho) r` over any X with `ℕ ↪o X`.
* `no_roots_of_least`: at a least limit rank with a moving map, the algebra of that rank has no root family over such X.
* `exists_rank_without_roots`: if any limit rank has a moving map, some limit rank b ≤ it has one while its algebra has no root family over any order containing ℕ.

So a bare moving rank map never yields a root family over an infinite order by a construction inside its own algebra. A witness for the critical test has to come from another well-ordered algebra. Together with Andretta–Dimonte's Claim 4.2 (the ω-th iterate at a least rank is ill-founded) this closes both natural sources at once; see the memo.

## Proof

A tower is h₀, h₁, … with h_m = (h_{m+1})_m · h_{m+1}, the m-th iterate of the next member applied to it. A root family over ℕ read along {0,…,m−1} is a tower (`tower_of_roots`), and a family over X restricts along ℕ ↪o X (`roots_map`).

1. **Critical sequences** (any embedding algebra). Left application is a homomorphism of critical sequences (`kappa_app`), and the m-th iterate fixes the first m critical points and shifts the rest (`iterate_low`, `iterate_high`). Hence κ_i(h_m) = κ_i(h_{m+1}) for i < m and κ_m(h_m) = κ_{m+1}(h_{m+1}). Put ν_i = κ_i(h_{i+1}). Then κ_i(h_m) = ν_i for all m > i (`Tower.nu_eq`), the ν_i increase, and ν_i < κ₀(h₀) (`Tower.nu_lt_diag`).
2. **Agreement.** In the algebra of the rank, for x ∈ V_{ν_m} and r > m the maps h_r and h_{r+1} agree at x (`Tower.step_agree`): h_r(x) = (i·h_{r+1})(i x) = i(h_{r+1} x) with i the r-th iterate, which fixes V_{ν_r} ∋ x, h_{r+1}(x).
3. **Restricted truth.** `Rel c φ v xs` is truth of φ with quantifiers restricted to c. It is first-order in the tuple and c (`Rel.plain`), so moving maps carry it to the images (`Rel.move`), and at c = V_a it is truth in (V_a, ∈) (`Rel.bridge`).
4. **An elementary chain.** The m-th iterate of h_{m+2} has critical point ν_m and sends it to ν_{m+1}, so V_{ν_m} ≺ V_{ν_{m+1}} (`Tower.rel_succ`). With ν = sup ν_i, induction on formulas gives V_{ν_m} ≺ V_ν (`Tower.rel_top`).
5. **The limit map.** h̄(x) = h_r(x) for x ∈ V_{ν_m}, r > m, maps V_ν to V_ν (`Tower.lim`, `Tower.lim_spec`). For a tuple in V_{ν_m}: truth in V_ν ⟺ in V_{ν_m} ⟺ (by h_{m+2}) in V_{ν_{m+1}} at the images ⟺ in V_ν at the images (`Tower.embedding`). It sends V_{ν₀} to V_{ν₁} (`Tower.embedding_moves`). ν ≤ κ₀(h₀) < λ and ν is a limit.

## Remarks [hand]

* The construction undoes iteration. If the ω-th iterate M_ω of j : V_λ → V_λ is well-founded, the maps g_m = j_{m,ω}(j) form a tower in the algebra of M_ω (g_m = (g_{m+1})_m · g_{m+1}). Its common critical points are the κ_i of j, their supremum is λ, and the limit map is j. So the theorem applied there returns (V_λ, j). This suggests that a tower in the algebra at λ is the same information as a lower rank whose ω-th iterate reaches λ; that converse is not proved.
* The proof uses no property of V beyond the rank hierarchy, graph codes and first-order transfer. It should hold verbatim for any `Horizon` with elementary levels, but I did not generalize it.

## Check

`lake build LogicUnity.CrossRepo.RootTowerRoots`: 10085 jobs, no errors. [Check.lean](Check.lean) passes both modules: 101 declarations including 82 theorems, dependencies only propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.

The reusable part is section `Relative` of the first module: restricted truth with its bridge to lower ranks and its transfer under moving maps. A Lean proof of Claim 4.2 itself would start from it and still needs the tree argument inside the iterate.
