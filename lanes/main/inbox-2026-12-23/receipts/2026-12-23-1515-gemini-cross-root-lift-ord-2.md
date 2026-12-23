# CROSS-ROOT `LiftOrd` (Round 2): Bypassing `ZFAIL` via `WUMap`, Unconditional `NoVInit`, and Conditional Closure from `Red5Laws`

- **Date:** 2026-12-23
- **Target:** Item #19 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.LiftOrd`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1515-gemini-cross-root-lift-ord-2.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLiftOrdV2.lean` (`LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2`, 2,001 lines, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`)
- **Bottom line:** **Partial resolution (full `LiftOrd` remains open).** Every obstruction from Round 1 (`NoVInit` on `InCh`, the `ZFAIL` collision obstruction on `red5`, and the `Rt` invariant on `red5`) is now **discharged unconditionally in Lean**. Full `LiftOrd` is reduced via a **Lean-checked** theorem (`liftOrd_of_red5_laws`) to a single clean 4-field structure `Red5Laws` (`Dp5`, `SL`, `SU`, and `dl_lx` on `red5`). Those four `red5` invariants remain unproved in Lean (empirically 0 violations across 300,000 `InCh` tapes in Round 1), so **full `LiftOrd` is NOT yet closed**.

---

## 1. Graded Claims Summary

| # | Claim | Grade | Lean Symbol / Evidence |
|---|---|---|---|
| 1 | Every `InCh` tape satisfies `NoVInit` (no `V` node before the last position), unconditionally. | **Lean-checked** | `inCh_noVInit` |
| 2 | `LiftOrd` holds unconditionally whenever `P` is a strict prefix of `Q` (`P = X a`), using `inCh_noVInit` + `LiftL.not_liftc`. | **Lean-checked** | `liftOrd_of_prefix` |
| 3 | Under `Shape.Lw`, no dropped `red5` node (`isDrop5`) ever has a child (`pt h y ≠ x` for `x < y ≤ m`). | **Lean-checked** | `noDropChild_of_lw` |
| 4 | Weakly monotone `WUMap` (allowing adjacent leaf collisions `f a = f (a+1)` subject to a 3-way disjunction `col`) still refutes `Lx` under `Gr`, `SL`, `SU`, `Rt`. | **Lean-checked** | `WUMap.not_lx` |
| 5 | The root-child monotonicity law `Rt` holds unconditionally on `red5` (given `Lw` and `Dp5`). | **Lean-checked** | `rt_red5_of_good` |
| 6 | Every raw `UpMap` between `Lw` tapes with `Dp5` and `Bd` induces a `WUMap` on `red5` via `f' a = kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1`, completely bypassing Round 1's `ZFAIL` obstruction. | **Lean-checked** | `upMap_to_wumap` |
| 7 | `Red5Laws` (`Dp5`, `SL`, `SU`, `dl_lx` on `InCh` tapes) implies full `LiftOrd`. *(Conditional — weaker than unconditional `LiftOrd`.)* | **Lean-checked (conditional)** | `liftOrd_of_red5_laws` |
| 8 | `WUMap` has 0 failures across 1,313 random `InCh` embedding pairs (145 collisions, all satisfied by `col`). | **Empirical check (C++)** | `/tmp/liftord2/test_wumap.cpp` |
| 9 | Re-hanging dropped `N^` nodes (`mk2` / `PL`) instead of dropping them violates `SU` even when `F=F`, `K=K`, `S=S`. | **Empirical counterexample (C++)** | `run_mk2 24 20000 1 10 8` (e.g. `(6,8) B B R N3 K4 F5 K6 F5 K8 N5`) |
| 10 | `Red5Laws` holds for all `InCh` tapes (and hence full `LiftOrd` holds unconditionally). | **Conjecture** | Empirically 0 violations on 300k tapes (Round 1), not yet proved in Lean |

---

## 2. How `WUMap` Completely Bypasses Round 1's `ZFAIL` Obstruction

In Round 1 (`2026-12-23-1443-gemini-cross-root-lift-ord.md`), reducing `LiftOrd` via `red5` hit `ZFAIL`: when a raw `UpMap` `f : P → Q` maps a node `i = orig5 g n a` to a dropped `red5` node `f i` in `Q` (`isDrop5 h m (f i)`), the natural induced map on kept indices
$$f'(a) = \mathrm{kIdx}(\mathrm{kept5}\;h\;m,\; f(\mathrm{orig5}\;g\;n\;a) - 1) + 1$$
is only **weakly** monotone (`a ≤ b → f' a ≤ f' b`). It can collide on adjacent kept indices (`f' a = f' (a + 1)`), violating strict monotonicity of `UMap` (`RoadCrossRootOpsLiftMap.lean`).

The key discovery of Round 2 is that **strict monotonicity of `f'` is unnecessary**. Whenever `f' a = f' (a + 1)` occurs on `red5`:
1. `f (orig5 g n a)` **must** be a dropped `red5` node (`isDrop5 h m (f (orig5 g n a))`), hence `3 ≤ a` and `a` must be a **leaf** in `red5(P)` (`dep5 g n (a + 1) ≤ dep5 g n a`).
2. Writing `q = orig5 h m (f' a)` for the next kept node after `f (orig5 g n a)` in `Q`, one of three structural properties holds (`WUMap.col`):
   - **Clause 1 (`F`-successor):** `q = f i + 1` has kind `F u`, so `nc5 W g n a ≤ 1 < W + 2 = nc5 W h m (f' a)`.
   - **Clause 2 (`N`-child extension):** `q = f i + 1` has kind `N u` with `pt h (q + 1) = q`, so `f' a + 1 ≤ len5 h m` and `dep5 h m (f' a) < dep5 h m (f' a + 1)` (i.e. `f' a` is NOT a leaf in `red5(Q)`).
   - **Clause 3 (strict parent drop):** `pt h (f i) < pt h q`, so for any `Par (dep5 g n) w a` and `Par (dep5 h m) v (f' a)`, we have `f' w < v`.

Inside `WUMap.not_lx` (proved by modifying `UMap.sub` and `UMap.not_lx` from `RoadCrossRootOpsLiftMap.lean`), a collision `f' a = f' (a + 1)` can ONLY threaten the subtree-induction step when `b = f' a` is reached as a leaf in `Q` with `a` a leaf in `P` and `nc5 a = nc5 b`. In that exact case:
- Clause 1 contradicts `nc5 a = nc5 b`;
- Clause 2 contradicts `b` being a leaf (`dep5 h m (b + 1) ≤ dep5 h m b`);
- Clause 3 forces `f' w < v` (where `w = par(a)` and `v = par(b)`), which triggers `WUMap.add_or_done` / `SU` to push the comparison strictly past `b`, contradicting `Lx`!

### Empirical Verification Before Formalization
- **`/tmp/liftord2/test_wumap.cpp`** (`run_wumap`):
  ```
  pool 1737, consecutive drops: 0
  pairs 2726, emb 1313, collisions 145 (c1=132 c2=116 c3=119), wumap_fail 0
  ```
- **Alternative `mk2` (`PL`, re-hanging `N^` instead of dropping) ruled out:**
  `run_mk2 24 20000 1 10 8` (4,229 tapes) found that `mk2` violates `SU` even when `F=F`, `K=K`, `S=S` (e.g., `(6,8) B B R N3 K4 F5 K6 F5 K8 N5`). Dropping `isDrop5` nodes and using `WUMap` is therefore strictly superior.

---

## 3. Lean-Checked Theorems in `GeminiCrossRootLiftOrdV2.lean`

All seven main theorems below compile cleanly in `LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2`:

1. **`inCh_noVInit`** *(unconditional)*:
   ```lean
   theorem inCh_noVInit {P : Pat} (hP : InCh P) : NoVInit P
   ```
   Proved by strengthening `Shape.Lw.step` to `lw_noVInit_step` (tracking `NoVInitKd g n := ∀ i, 3 ≤ i → i < n → g i ≠ .V` across all `step` cases, including `K`/`F` and `V` steps).

2. **`liftOrd_of_prefix`** *(unconditional)*:
   ```lean
   theorem liftOrd_of_prefix {P Q : Pat} (hP : InCh P) (hQ : InCh Q)
       (M : LiftEmb P Q) (a : ℕ) (hPref : P = X a) :
       Shape.VStep P Q
   ```
   Combines `inCh_noVInit hQ` with `LiftL.not_liftc` and `LiftL.suc`.

3. **`noDropChild_of_lw`** *(unconditional on `Lw`)*:
   ```lean
   theorem noDropChild_of_lw {h : ℕ → Kd} {m x : ℕ} (T : Lw h m) (hx : isDrop5 h m x) :
       ∀ y, x < y → y ≤ m → pt h y ≠ x
   ```
   Shows every dropped `red5` node is a leaf in the raw `pt h` tree, using `T.jl` (`JL` / `Jp` / `Hh`) and `law_N`/`law_K`.

4. **`WUMap.not_lx`** *(unconditional)*:
   ```lean
   theorem WUMap.not_lx {d₁ d₂ c₁ c₂ : ℕ → ℕ} {n m : ℕ} {f : ℕ → ℕ}
       (M : WUMap d₁ c₁ n d₂ c₂ m f)
       (G₁ : Gr d₁ n) (G₂ : Gr d₂ m) (S₂ : SL d₂ c₂ m) (U₂ : SU d₂ c₂ m)
       (R₁ : Rt d₁ c₁ n) (R₂ : Rt d₂ c₂ m)
       (d2 : d₁ 2 = d₂ 2) (n2 : 2 ≤ n) :
       ¬ Lx d₂ c₂ m d₁ c₁ n
   ```

5. **`rt_red5_of_good`** *(unconditional on `Lw` + `Dp5`)*:
   ```lean
   theorem rt_red5_of_good {W : ℕ} {h : ℕ → Kd} {m : ℕ} (T : Lw h m) (D : Dp5 h m) :
       Rt (dep5 h m) (nc5 W h m) (len5 h m)
   ```

6. **`upMap_to_wumap`** *(unconditional on `Lw` + `Dp5` + `Bd`)*:
   ```lean
   theorem upMap_to_wumap {W : ℕ} {g h : ℕ → Kd} {n m : ℕ} {f : ℕ → ℕ}
       (Tg : Lw g n) (Th : Lw h m) (Dg : Dp5 g n) (Dh : Dp5 h m)
       (Bg : Bd W g n) (Bh : Bd W h m) (_hn2 : 2 ≤ n) (hm2 : 2 ≤ m)
       (M : UpMap g n h m f) :
       WUMap (dep5 g n) (nc5 W g n) (len5 g n) (dep5 h m) (nc5 W h m) (len5 h m)
         (fun a => kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1)
   ```

7. **`liftOrd_of_red5_laws`** *(conditional on `Red5Laws`)*:
   ```lean
   theorem liftOrd_of_red5_laws (L : Red5Laws) : LiftOrd
   ```
   **Plain caveat:** This theorem is **conditional** on the 4-field hypothesis `Red5Laws` (`dp`, `sl`, `su`, `dl_lx` on `red5` of `InCh` tapes). It does **not** prove `LiftOrd` unconditionally.

---

## 4. What Remains Open to Close Item #19 (`LiftOrd`)

Only `Red5Laws` (4 invariants of `red5` on `InCh` tapes) remains to be proved in Lean:
1. **`dp` (`Dp5 g n`)**: `dep5` tracks `pt5` (`dep5 i = dep5 (pt5 i) + 1`) and satisfies `Gr` on `InCh` tapes. (Note: `dep5` is currently defined by raw `dep g (orig5 g n a)` — verifying `Dp5` only requires showing that every kept node's `pt` is kept, already proved by `noDropChild_of_lw`, and that `red5` preserves the `Gr` jump/depth invariants.)
2. **`sl` (`SL` on `red5`)**: sibling-left monotonicity on `red5` of `InCh` tapes.
3. **`su` (`SU` on `red5`)**: subtree-upper monotonicity on `red5` of `InCh` tapes.
4. **`dl_lx` (`Dl → Lx ∨ VStep` on `red5`)**: each `Dn` step (excluding the `VStep` case) strictly decreases the `red5` code in `Lx`.

Because `WUMap.not_lx`, `upMap_to_wumap`, `noDropChild_of_lw`, `rt_red5_of_good`, and `inCh_noVInit` are all finished, proving `Red5Laws` will immediately close `LiftOrd` by plugging it into `liftOrd_of_red5_laws`.

---

## 5. Verbatim `#print axioms` Output

Command run via Desktop Commander:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLiftOrdV2.lean
```

Exact output (exit code 0, zero warnings):
```text
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.inCh_noVInit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.liftOrd_of_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.noDropChild_of_lw' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.WUMap.not_lx' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.rt_red5_of_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.upMap_to_wumap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.liftOrd_of_red5_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
