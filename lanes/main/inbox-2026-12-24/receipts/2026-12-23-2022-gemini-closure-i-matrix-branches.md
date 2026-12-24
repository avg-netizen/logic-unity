## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CLOSURE on I (`S = K`): Fixed-Endpoint Matrix Reduction, Request Transfer, and All-Roof Trichotomy

- **Target**: Item #4 of `lanes/main/BLOCKED-OPUS56.md` (`CLOSURE on I`, `S = K`, i.e. `stageOneI reg = leastCoreI reg`).
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-2022-gemini-closure-i-matrix-branches.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIMatrixBranches.lean` (`LogicUnity.CrossRepo.GeminiClosureIMatrixBranches`, self-contained against the repository — imports only `ImageCoreExchangeAllRoofs` and `ImageCoreCofinalLiftSingleCoinduction`, with no dependency on unfiled inbox files).
- **Status of main target**: **Open (partial structural advance, not a proof of `S = K`)**. Plainly stated: this memo does **not** settle `stageOneI reg = leastCoreI reg` and does **not** eliminate any of the three branches of the matrix trichotomy. It packages a self-contained, repo-compiling all-roof refinement of the `ReplyMatrix` obstruction together with fixed-endpoint quantification and singleton request transfer across the approximating sequence `B i`.

---

## 1. Results and Grades

All theorems below are **Lean-checked** in `LogicUnity.CrossRepo.GeminiClosureIMatrixBranches` (zero `sorry`, zero `native_decide`, standard axioms only).

1. **Fixed-endpoint gap equivalence (`CutLimit.matrix_iff_fixed_b`)** — *Lean-checked*
   Strengthens `CutLimit.matrix_iff` (`ImageCoreCrossingMatrixGap.lean`) by hoisting the limiting endpoint `b` outside the cofinal cut quantifier `∀ t < S, ∃ q > t`:
   $$S < K \iff \exists p, xs, l, x, b,\; \forall t < S,\; \exists q > t,\; \exists Y, B,\; \mathrm{ReplyMatrix}\;\mathrm{reg}\;S\;p\;xs\;l\;x\;q\;b\;Y\;B.$$
   Thus a putative counterexample `S < K` exhibits a *single* fixed endpoint row `W ++ [b]` (where `W := xs.take l ++ [x] ++ xs.drop l`) failing at cofinally many cuts `q < S`, not a moving endpoint `b(q)`.

2. **All-roof failure and triple monotonicity (`ReplyMatrix.absent_above`, `ReplyMatrix.triple_absent_above`)** — *Lean-checked*
   For any `m : ReplyMatrix reg d p xs l x q b Y B`:
   - `∀ y ≥ q, ¬Fact (extendPair xs l x b ++ [y]) (l + 1)` (via `Cut.descend` from `m.absent`).
   - If `¬Fact [B i, b, q] 1`, then `∀ y ≥ q, ¬Fact [B i, b, y] 1`.

3. **Singleton request transfer (`ReplyMatrix.req_transfer`)** — *Lean-checked*
   Because `(extendPair xs l x z ++ [y]).take (l + 1) = xs.take l ++ [x]` and `(extendPair xs l x z ++ [y]).drop (l + 1) = xs.drop l ++ [z, y]` with `xs.drop l` nonempty and strictly below `B i < b < q ≤ y`, **any** singleton request `a` valid on `extendPair xs l x b ++ [q]` is simultaneously valid on `extendPair xs l x (B i) ++ [y]` for **every** `i : ℕ` and **every** `y ≥ q`.

4. **Uniform reply extraction and crossing-vs-interleaving dichotomy (`ReplyMatrix.branch2_replies`, `ReplyMatrix.branch2_dichotomy`)** — *Lean-checked*
   Given any `ReqAt (extendPair xs l x b ++ [q]) (l + 1) [a]` (such as the failing request in Branch 2):
   - Every `i : ℕ` admits an answer `y_i` with `B i < y_i < q`, `Answer (BelowR Fact (Y i)) (W ++ [B i] ++ [Y i]) (l + 1) [a] [y_i]`, `Answer (BelowR Fact q) (W ++ [B i] ++ [q]) (l + 1) [a] [y_i]`, and `Fact (extendPair (W ++ [B i]) (l + 1) a y_i ++ [z]) (l + 2)` for all `z ∈ [q, Y i]`.
   - Consequently, either:
     - **(Crossing/hitting `b`)**: `∃ i y, b ≤ y ∧ y < q` with the extended `(l + 2)`-row holding on `[q, Y i]`, or
     - **(Cofinal interleaving below `b`)**: there is a strictly increasing `g : ℕ → ℕ` and `y : ℕ → Ω` with `B (g k) < y k < B (g (k + 1)) < b`, cofinal in `b`, whose `(l + 2)`-rows hold across `[q, Y (g k)]`.

5. **All-roof 3-way trichotomy (`ReplyMatrix.trichotomy_at_roof`, `ReplyMatrix.trichotomy_at_q`, `ReplyMatrix.trichotomy_at_Y`)** — *Lean-checked*
   Self-contained repo-level version of Dot's `BadOne` / `OneDepth` / `basic_cut_wide` / `OneFan` / `basic_jump_support` machinery, extended from `q` to every roof `r ≥ q` where a tail `i ≥ j` satisfies `Fact (W ++ [B i] ++ [r]) (l + 1)` (in particular `r = q` with `j = 0`, and every `r = Y j` with tail `i ≥ j`):
   - **Branch 1 (`¬Basic` at `r`)**: a single finite set `F ⊂ [0, r)` defeats every `i ≥ j` simultaneously — both `∀ y ≥ r, ¬Fact [B i, b, y] 1` and every `PosCopy (B i)` on `F ∪ W.toFinset ∪ {b}` sending `b ↦ B i` pushes some `z ∈ F` to `≥ r`.
   - **Branch 2a (`Basic` at `r` + finite positive `OneDepth r (n + 1)`)**: `Basic` holds at `r`, and there is a singleton request `a` on `W ++ [b] ++ [r]` whose every valid answer `y` fails at depth `n` (`OneDepth r n`).
   - **Branch 2b (`Basic` at `r` + infinite depth)**: `Basic` holds at `r` and `OneFan q r p (W ++ [b]) (l + 1)` holds — notably, even at higher roofs `r = Y j`, every non-depth-0 successor along the fan remains confined strictly below **`q`** (not merely below `Y j`), because `basic_cut_wide` applies with `Cut q` at arbitrary roof `z = Y j`.

---

## 2. What Remains Open for `CLOSURE on I` (`S = K`)

- **Branch 1 (`¬Basic` at `q` or `Y j`)**: Needs a mechanism (e.g., from `ReplyMatrix.survives` / `ReflectionTests` or `Covers O S` + fixed `b` across cofinal `q < S`) producing a `PosCopy (B i)` on `F ∪ W.toFinset ∪ {b}` with `f b = B i` and `f '' F ⊂ [0, r)` for some `i ≥ j`, which would directly contradict Branch 1.
- **Branches 2a and 2b (`Basic` at `q` / `Y j`)**: Even with `req_transfer` and `branch2_dichotomy` supplying `y_i ∈ (B i, q)` for every `i`, `Answer` at `W ++ [b] ++ [q]` requires `Fact (W' ++ [b, y]) (l + 2)` rather than `Fact (W' ++ [B i, y_i]) (l + 2)`. Bridging `B i ↦ b` inside the extended `(l + 2)`-row (or showing that `ReflectionTests` prevents a `q`-confined `OneFan` / finite-depth refutation on `W ++ [b]`) remains open (*conjecture / open problem*).

---

## 3. Lean Verification & Verbatim `#print axioms`

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIMatrixBranches.lean
```
Exit status: `0` (no errors, no warnings).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.basic_cut_wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.BadOne.fan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.basic_jump_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.CutLimit.matrix_iff_fixed_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.absent_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.triple_absent_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.req_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.branch2_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.branch2_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.trichotomy_at_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.trichotomy_at_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.trichotomy_at_Y' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
