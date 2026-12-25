# CROSS-ROOT: General Finite-Veblen Index Rule, Level Descent, and a Computable Table Below $\varphi(\omega, 0)$ (Row 25 / Row 13)

- **Date:** 2026-12-24
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1423-gemini-cross-root-eps-level.md`
- **Target:** Row 25 of `lanes/main/BLOCKED-OPUS56.md` (general rule for blocks with the $\varepsilon$-jump in the cone from $\zeta_\omega$ onward below $C$), advancing Row 13 / Queue target **CROSS-ROOT** (`NamesC`).
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsLevel.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootEpsLevel`, compiles cleanly against the repo as-is with zero `sorry`, zero `native_decide`, zero warnings).

---

## 1. Summary of Results

We prove the **general level-$k$ index rule** and **uniform finite-level descent** for the Veblen hierarchy $f_k = \varphi(k + 1, \cdot)$ (`GeminiCrossRootFreeBaseVeblen.fVeb k`), upgrading the non-computable `InCone` existence in `GeminiCrossRootFreeBaseVeblen` to `InPlace factorRows` and a **single computable table** `phiOmTab : ℕ → Pat` whose entries are allowed at every supported base (`AtomsOk T phiOmTab`) and which hits **every** epsilon number below $\varphi(\omega, 0) = \sup_{k < \omega} \varphi(k + 1, 0)$.

Joining `phiOmTab` with `tabW` (`RoadCrossRootEpsZetaNames`) produces `tabPhiOm`, which:
1. Covers every epsilon number below $H$ outside $[\varphi(\omega, 0), C)$ (`tabPhiOm_spec`),
2. Gives settled product and power on names below $\varphi(\omega, 0)$ (`op_below_phiOm`),
3. Extends `NamedC tabW` to `NamedC tabPhiOm` with `Open.Names (NamedC tabPhiOm)` (`named_tabPhiOm`, `names_tabPhiOm`), and
4. Narrows the remaining `NamesC` gap from $[\zeta_\omega, C)$ (`namesC_of_zetaOm_gap`) to **$[\varphi(\omega, 0), C)$** (`namesC_of_phiOm_gap`).

### Scope and Honest Limitations (Plain Statement)
- **What is resolved:** Both concrete sub-problems explicitly named in `lanes/main/agents-2026-12-23/eps-zeta/NOTE.md` and Row 25 of `BLOCKED-OPUS56.md` for finite Veblen levels:
  1. The **general index rule** at every finite level $k$ (`emitK`, `QFits.closeK`, `emitK_spec`): given any block $U$ of rank $\varphi(k + 1, a)$ with $U \mathbin{++} \mathrm{segK}\,k\,U\,(\mathrm{slot}\,U)$ in place below `factorRows` and digits for $y < \varphi(k + 1, a)$, `emitK k U (weightDigits ds)` is a block of rank $\varphi(k + 1, a + y)$ whose level-$k$ closure `closeAt _ (feed k _)` is in place below `factorRows` (at $k = 0$, this closure is literally `Product.advance`, i.e. the $\varepsilon$-jump in the cone).
  2. The **level $k \to k + 1$ step and uniform descent** from level $k$ down to level $0$ (`descend`, `descend_ok`, `descend_complete`), yielding a computable table `phiOmTab` covering all epsilon numbers below $\varphi(\omega, 0)$.
- **What remains open (weaker than full `NamesC`):** This does **not** prove `NamesC` and does **not** yet reach $C = \text{coreBound}$. The stretch $[\varphi(\omega, 0), C)$ — starting at $\varphi(\omega, 0)$ itself and continuing through transfinite Veblen levels, $\Gamma_0$, and up to $C$ — remains open. Reaching $[\varphi(\omega, 0), C)$ requires a transfinite-level mechanism (induction along the outer calls of `factorRows` beyond the single fixed 2-hop tape `phiOmegaTape`), not just iterating finite `feed k`.

---

## 2. Claim Grading

| Claim | Grade | Location in `GeminiCrossRootEpsLevel.lean` |
|---|---|---|
| `phiOmegaTape`, `zeroBase k`, `close_atom k`, `seq_atom_seg_place k j`, and `seq_feed_seg_place k` are `InPlace factorRows` | **Lean-checked** | `phiOmegaTape_place`, `zeroBase_place`, `close_atom_place`, `seq_atom_seg_place`, `seq_feed_seg_place` |
| At $k = 0$, `closeAt U (feed 0 (slot U)) = Product.advance U` | **Lean-checked** | `closeAt_feed_zero` |
| General level-$k$ index rule: `emitK k U (weightDigits ds)` has rank $\varphi(k + 1, a + y)$ and `closeAt _ (feed k _)` is `InPlace factorRows` | **Lean-checked** | `QFits.closeK`, `emitK_spec` |
| Every entry of `phiOmTab` is a block of some $\varepsilon_a$ with `Product.advance` in place below `factorRows`, hence `AtomsOk T phiOmTab` for every supported base `Jumps T F` | **Lean-checked** | `stepEmit_sound`, `descend_ok`, `phiOmTab_ok` |
| Every $\varepsilon_a < \varphi(\omega, 0)$ is the rank of `phiOmTab n` for some `n` | **Lean-checked** | `stepEmit_complete`, `descend_complete`, `phiOmTab_all` |
| `phiOmTab` is computable | **Lean-checked** | `c_vebFeed`, `c_segK`, `c_emitK`, `c_stepEmit`, `c_descend`, `phiOmTab_computable` |
| Combined spec `phiOmTab_spec` and joined table `tabPhiOm_spec` covering $(0, \varphi(\omega, 0)) \cup [C, H)$ | **Lean-checked** | `phiOmTab_spec`, `tabPhiOm_ok`, `tabPhiOm_spec` |
| Settled product and power on names below $\varphi(\omega, 0)$ | **Lean-checked** | `cl_below_phiOm`, `op_below_phiOm` |
| `NamedC tabW ⊆ NamedC tabPhiOm` and `Open.Names (NamedC tabPhiOm)` | **Lean-checked** | `named_tabPhiOm`, `names_tabPhiOm` |
| Reduction of `NamesC` to a computable allowed table on $[\varphi(\omega, 0), C)$ | **Lean-checked** | `namesC_of_phiOm_gap` |
| Extending the computable table across $[\varphi(\omega, 0), C)$ to settle `NamesC` | **Conjecture / Open** | Requires transfinite-level descent along the calls of `factorRows` |

---

## 3. Technical Architecture

1. **Upgrading `InCone` to `InPlace factorRows` (Part 1):**
   `GeminiCrossRootFreeBaseVeblen.phiOmegaTape_walk` shows `phiOmegaTape` is reached from `stem ++ factorRows` in 2 hops (`[.cut 7, .call 0, .cut 7, .call 0]`), verified by `cwalk` (`by decide`). Applying `inplace_complete` yields `phiOmegaTape_place : InPlace factorRows phiOmegaTape`, and applying `inplace_close` yields `zeroBase_place k`, `close_atom_place k`, `seq_atom_seg_place k j`, and `seq_feed_seg_place k`.
2. **General Level-$k$ Index Rule (Part 2):**
   Define `emitK k U ds` by iterating `Product.sequence V (segK k W (slot V)) d` over `(W, d) :: ds`. By induction on `QFits U ds y` (`QFits.closeK`), using `GeminiCrossRootFreeBaseVeblen.lift_actK`, `digitK`, `inplace_feed_succ`, and `segK_mono`, we prove simultaneously:
   - `Block (emitK k U ds) (fVeb k (a + y))`,
   - `0 < (emitK k U ds).length`, and
   - `InPlace (U ++ segK k U (slot U)) (closeAt (emitK k U ds) (feed k (slot (emitK k U ds))))`.
   Composing with `weightFits` (from `DotCrossRootGapEmit`) gives `emitK_spec`.
3. **Uniform Descent and `phiOmTab` (Parts 3–5):**
   - `stepEmit k W f i : Option Pat` checks `(cwalk (RoadCrossRoot.family epsStep i.1) i.2).isSome`, runs `endpointE epsStep f (stem ++ W)` and `digitsOf epsStep (i.1 + 1) f i`, compares `ltE epsStep i m`, and emits `emitK k W (weightDigits r.1)`.
   - `descend : List ℕ → Pat → Pat` takes a list of length $k$ encoding $(j, f, i)$ at levels $k-1, k-2, \dots, 0$: at each step it builds the stair spine `W := Product.sequence U (feed (k + 1) (slot U)) j`, applies `stepEmit k W f i`, and recurses to level $k - 1$.
   - `phiOmTab n` decodes `lstN n` as `x₀ :: rest` with `k = rest.length`, starts from `W₀ := Product.sequence atomRows (feed (k + 1) 5) (j₀ + 1)`, runs `stepEmit k W₀ f₀ i₀`, and descends through `rest`.
   - Computability follows directly from `comp` / `comp_rec` via `@[rcomp]` rules `c_vebFeed`, `c_segK`, `c_emitK`, `c_stepEmit`, `c_descend`.

---

## 4. Verification & `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsLevel.lean
```

Exact output (`EXIT_CODE=0`, zero warnings, zero errors):
```text
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.emitK_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_computable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.tabPhiOm_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.op_below_phiOm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.named_tabPhiOm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.names_tabPhiOm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.namesC_of_phiOm_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
