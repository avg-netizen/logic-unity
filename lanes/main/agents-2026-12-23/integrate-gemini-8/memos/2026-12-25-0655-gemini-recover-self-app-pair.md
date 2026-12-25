# Row 12 (`RECOVER`): Unconditional All-`n` Multi-Point Invariance for Self-Application Pairs `{w, .app w w}`

## Main Theorems (Exact Lean Statements)

In `LogicUnity.CrossRepo.GeminiRecoverSelfAppPair` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverSelfAppPair.lean`) [Lean]:

```lean
theorem fin_invariant_self_app_pair
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code) (P : Pattern I) :
    Observes (universeComp ho) z ({w, .app w w} : Set Code) P ↔
      Observes (universeComp ho') z' ({w, .app w w} : Set Code) P

theorem fin_transfer_self_app_movers
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (g : Self ho)
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'} (g' : Self ho')
    {I : Type w} [Finite I] (x : I → Set.Iio o) :
    ∃ y : I → Set.Iio o',
      (∀ i j, x i < x j ↔ y i < y j) ∧
      (∀ i j, (universeAlgebra ho).act g (x i) = x j ↔
        (universeAlgebra ho').act g' (y i) = y j) ∧
      (∀ i j, (universeAlgebra ho).act ((universeAlgebra ho).app g g) (x i) = x j ↔
        (universeAlgebra ho').act ((universeAlgebra ho').app g' g') (y i) = y j)
```

## Verdict

This settles the claimed narrow question completely — unconditional finite-pattern invariance for every self-application pair `{w, .app w w}` at arbitrary depth and arbitrary finite `I` (allowing coincident edges and arbitrarily many points moved simultaneously by both `w` and `.app w w`, with no stage bound and no `Leveled` hypothesis) — and settles a new overlapping-domain, multi-point slice of Row 12 (`RECOVER`), without settling general finite code sets `W` [Lean].

## What Is Still Open

- **Row 12 (`RECOVER`) in full**: unconditional `Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P` for arbitrary finite `I` and arbitrary finite code sets `W : Set Code` (e.g., general overlapping pairs `{w₁, w₂}` where `w₂` is not `.app w₁ w₁`, triples `{w, .app w w, .app w (.app w w)}`, or full stage-`n` code sets beyond stage 5) remains open [source].
- **Extension of the polynomial-coordinate method**: the present proof uses the universal adjoint pullback law `u < adj g ((g · g) x) ↔ adj g u < adj g x` for `x ∉ ran(g)` together with `evalPoly g' L` to model `(g, g · g)` uniformly [Lean]. Extending this coordinate model to right-nested towers `{w, w · w, w · (w · w), ...}` or to general pairs `{w₁, w₂}` with `crit w₁ < crit w₂` where `w₂ ≠ w₁ · w₁` (and hence `w₂` need not satisfy `w₂ (w₁ x) = w₁ (w₁ x)`) is open [hand].

## Axiom Audit

Verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverSelfAppPair.lean` (exit code 0, zero warnings, no `sorry`, no `native_decide`, does not import `RoadFiniteProofOrder`) [Lean]:

```text
'LogicUnity.CrossRepo.GeminiRecoverSelfAppPair.fin_transfer_self_app_movers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSelfAppPair.fin_transfer_self_app_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverSelfAppPair.fin_invariant_self_app_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture

1. **Adjoint and rank structure (`MoverPairStructure`)** [Lean]: Let `κ g r = g^[r](crit g)`. Using `add_lt_crit` and `act_add` (`GeminiRecoverUnrelatedMovers2`) [source], every `x ≥ κ g 0` has a unique rank `rk g x` with `κ g r ≤ x < κ g (r + 1)` (`rk_spec`), satisfying `rk g (g x) = rk g x + 1` and `rk g (h x) = rk g x + 1` for `x ≥ κ g 1` where `h := g · g`. Using `act_app_lt_act_iff` and `act_app_eq_act_iff` [source], for every `x ∉ ran(g)` we prove `h x ∉ ran(g)` (`not_mem_range_selfApp`) and the exact adjoint pullback law `u < adj g (h x) ↔ adj g u < adj g x` (`lt_adj_selfApp_iff`), hence `adj g (h x) < adj g (h y) ↔ adj g x < adj g y` and `adj g (h x) = adj g (h y) ↔ adj g x = adj g y`.
2. **Polynomial target model (`PolynomialModel`)** [Lean]: For any list `L = [a_r, ..., a_0] : List ℕ`, `evalPoly g' L` evaluates `κ'_r · a_r + ... + κ'_0 · a_0 < κ'_{r+1} < o'` using `add_lt_kappa` and `act_natAdd`. It satisfies `g' (evalPoly g' L) = evalPoly g' (L ++ [0])` (`act_evalPoly`), `h' (evalPoly g' L) = evalPoly g' (insertZero L)` (`act_selfApp_evalPoly`), and strict monotonicity under length-lex order `PolyLT` on positive-head lists (`evalPoly_strictMono`).
3. **Downward closure and inductive rational-list embedding (`RatListDensity`, `InductiveEmbedding`)** [Lean]: Given finite `S = range x`, close `S_mov = {a ∈ S | κ g 0 ≤ a}` downward under `g⁻¹` and `h⁻¹` in `M + 1` steps (`exists_downward_closed`, where `M = sup_{S_mov} rk g`). By induction on rank `r = 0, ..., M`, construct `φ : Set.Iio o → List ℚ` satisfying `LayerInv g T M φ`: valid length-`(r+1)` coordinates, strict order isomorphism on `T_r`, exact `g`-append-0 and `h`-insertZero equations, exact `ran(g)` and `ran(h)` characterization on `T_r`, and exact `adj g`-prefix separation against `T_{r-1}` and monotonicity on `T_r \ ran(g)`.
4. **Compression and transfer (`TransferAndInvariance`)** [Lean]: Order-preservingly compress the finite coordinate set `Q = {0} ∪ ⋃_{a ∈ T} (φ a)` to `ℕ` via `ρ q = |{q' ∈ Q | q' < q}|` (`ρ 0 = 0`), map `S_fix` to finite ordinals `< ω < κ'_0` and `T` to `evalPoly g' ((φ a).map ρ)`, and conclude `fin_transfer_self_app_movers`, `fin_transfer_self_app_pair`, and `fin_invariant_self_app_pair`.
