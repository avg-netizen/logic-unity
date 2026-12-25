# CROSS-ROOT: Transfinite Veblen Epsilon Table up to `φ(ω, φ(ω, 0))`

- **Date**: 2026-12-24
- **Target**: `BLOCKED-OPUS56.md` Rows 13 & 25 (Queue target **CROSS-ROOT** / `NamesC` in `ROADMAP.md`): advancing computable epsilon tables with `AtomsOk epsStep` past the finite-level Veblen barrier `φ(ω, 0)` into the transfinite Veblen hierarchy up to `φ(ω, φ(ω, 0)) < coreBound`.
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsTransfinite.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite`)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1532-gemini-cross-root-eps-transfinite.md`
- **Build check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsTransfinite.lean` — **PASS** (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`, self-contained against the repository as-is).

---

## 1. Summary of Results (Graded)

1. **Transfinite Veblen function `φ(ω, ·)` and cofinality** (**Lean-checked**):
   - `fVebOm := derivFamily fVeb` is normal (`fVebOm_normal`), fixes every finite Veblen function `fVeb k (fVebOm a) = fVebOm a` (`fVeb_fix_fVebOm`), and satisfies `fVebOm 0 = phiOmega` (`fVebOm_zero`).
   - For every ordinal `a`, `⨆ k : ℕ, fVeb k (fVebOm a + fVebOm a) = fVebOm (a + 1)` (`iSup_fVeb_double_fVebOm`) and `⨆ m : ℕ, step1 (2 ^ (m + 1)) (fVebOm a) = fVebOm (a + 1)` (`iSup_step1_fVebOm`).

2. **`φ(ω, ·)` segment, lifting theorem, and index rule** (**Lean-checked**):
   - The 3-row segment `stepOmPure p = [stub p, back p (p + 1), nodeRow (p + 1) (p + 2)]` satisfies `U ++ stepOmPure (slot U) = closeAt (U ++ [stub (slot U)]) [back (slot U) (slot U + 1)]` (`stepOmPure_eq_close`) and advances `Block U (fVebOm a)` to `Block (U ++ stepOmPure (slot U)) (fVebOm (a + 1))` (`stepOmPure_rank`).
   - Its standard placed lift `segOmPure V := Product.placed stepOmPure V` satisfies `lift_rankOm`: for every `Block V b` (including `V = []`, `b = 1` — no `weightDigits` re-weighting needed) and `Block U (fVebOm a)` with `0 < U.length`, `Block (U ++ segOmPure V (slot U)) (fVebOm (a + b))`.
   - `emitOm_spec` proves the `φ(ω, ·)` index rule: given digits `Fits R ds y` with `y < fVebOm a` and `InPlace factorRows (U ++ segOmPure U (slot U))`, `emitOm U ds` has rank `fVebOm (a + y)` and `InPlace factorRows (emitOm U ds ++ stepOmPure (slot (emitOm U ds)))`.

3. **Concrete witness `omegaBase`, `omegaTop`, and strict bound below `coreBound`** (**Lean-checked**):
   - Using the level-3 back-link `back3 p j = ([3, 4, p, p + 1, j, j + 1], 3)`, the 4-row witness `omegaBase = [nodeRow 3 4, stub 5, back 5 6, back3 5 7]` has `M`-child `phiOmegaTape` and exact rank `fVebOm 0 = φ(ω, 0)` (`omegaBase_rank`).
   - The 8-row witness `omegaTop = (omegaBase ++ stepOmPure 8) ++ [back 8 11]` has exact rank `phiOmTop = φ(ω, φ(ω, 0))` (`omegaTop_rank`).
   - A 17-step literal walk (`omegaTop_walk`, verified by `decide +kernel`) reaches `stem ++ omegaTop` from `stem ++ factorRows`, yielding `InPlace factorRows omegaTop` (`omegaTop_place`) and `InPlace factorRows (omegaBase ++ segOmPure omegaBase (slot omegaBase))` (`omegaBase_seg_place`).
   - The same 17-step walk from `rawStep (stem ++ factorRows) 0` (`omegaTop_from_fs0`) proves `core_entries_phiOmTop` (`φ(ω, φ(ω, 0)) ≤ (CNam.fs u n).ord < coreBound` for `u.ord = coreBound`) and `phiOmTop_lt_core : phiOmTop < coreBound`.

4. **Computable epsilon table up to `φ(ω, φ(ω, 0))` and `NamesC` reduction** (**Lean-checked**):
   - `phiOmTab` covers all `ε_ a < φ(ω, 0)`; `hiOmTab` covers all `ε_ a ∈ [φ(ω, 0), φ(ω, φ(ω, 0)))` by emitting the `φ(ω, ·)` index `y < φ(ω, 0)` from `omegaBase` and descending from the finite Veblen level `k` (`stepOmPure_segK_place`, `stepOmPure_advance_place`, `descend`).
   - `phiOmTopTab := zipTab phiOmTab hiOmTab` satisfies `phiOmTopTab_spec`: computable (`phiOmTopTab_computable`), `AtomsOk epsStep phiOmTopTab` (`phiOmTopTab_ok`), and covers every `ε_ a < φ(ω, φ(ω, 0))` (`phiOmTopTab_all`).
   - Joining with `tabW` gives `tabTrans := zipTab tabW phiOmTopTab` (`tabTrans_spec`), settling product and power below `φ(ω, φ(ω, 0))` (`op_below_phiOmTop`), preserving `NamedC tabW` (`named_tabTrans`), giving `Open.Names (NamedC tabTrans)` (`names_tabTrans`), and narrowing the remaining `NamesC` gap to `[φ(ω, φ(ω, 0)), coreBound)` (`namesC_of_phiOmTop_gap`).

---

## 2. Scope, Limitations, and What Remains Open

- **Plain statement of what this does and does not solve**: This result is a genuine step past the finite-level Veblen barrier `φ(ω, 0)` into the transfinite Veblen hierarchy, narrowing the `NamesC` epsilon-table gap from `[ζ_ω, coreBound)` (in the repo) and `[φ(ω, 0), coreBound)` (in inbox deliverable `2026-12-24-1423-gemini-cross-root-eps-level`) to **`[φ(ω, φ(ω, 0)), coreBound)`**. It does **not** close `NamesC`: `φ(ω, φ(ω, 0))` is still strictly below `φ(ω + 1, 0)`, `Γ₀`, and `coreBound = gain 1 = smallVeblenOrdinal`.
- **Structural bottleneck for going further** (**hand observation / conjecture**):
  - `omegaTop` uses one level-3 back-link (`back3`) inside `omegaBase` and one standard back-link (`back 8 11`) on top of `stepOmPure 8` to reach `φ(ω, φ(ω, 0))`. Iterating `φ(ω, ·)` further (e.g., to `φ(ω + 1, 0)`) and climbing to higher transfinite Veblen levels `φ(α, β)` and `Γ₀` requires a uniform construction of higher-order back-links/closures and a computable ordinal-notation descent all the way up to `coreBound`.
- **Numerical values**: All ordinals proved here are `≥ ε₀` (`φ(ω, 0)`, `φ(ω, φ(ω, 0))`, `coreBound`), so no sub-`ε₀` numerical values requiring `R1Calculator` appear. All concrete tape reductions (`omegaBase_rank`, `omegaTop_walk`, `omegaTop_from_fs0`, `phiOmegaTape_walk_cwalk`) are checked by Lean's kernel (`decide` / `decide +kernel`).

---

## 3. Verbatim `#print axioms` Output

Command run:
```
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsTransfinite.lean
```

Output (`EXIT=0`):
```
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.omegaBase_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.omegaTop_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTop_lt_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.emitOm_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_computable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.tabTrans_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.op_below_phiOmTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.named_tabTrans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.names_tabTrans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.namesC_of_phiOmTop_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
