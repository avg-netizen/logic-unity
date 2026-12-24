## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Primitive Recursive `ClosedJ` Test on Arbitrary Joint (Order + Sums + Movers) Patterns

- **Date**: 2026-12-24
- **Target**: Open item #5 of `/srv/vault/projects/logic-unity/lanes/main/agents-2026-12-23/movers-sums/NOTE.md` (sub-item of **Row 21** of `BLOCKED-OPUS56.md` / `ROADMAP.md` Stage 3 — ONE MEASURE):
  > *"With sums, 'closed' means 'given by seeds and names' (`gen D v N` with `D` closed). It is not a test on an arbitrary list of facts. For order and movers alone `Closed` is a primitive recursive test."*
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasBothClosedPrimrec.lean` (`LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec`)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0218-gemini-stage3-movers-sums-closed-test.md`
- **Verification**: Compiled cleanly against the repository as-is via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasBothClosedPrimrec.lean` (exit code 0, zero warnings/errors, zero `sorry`, zero `native_decide`).

---

## 1. Summary of Result

We replace the existential "given by seeds and names" notion (`gen D v N` with `D` closed) with an explicit, syntax-only, **primitive recursive** predicate `ClosedJ : JDat → Prop` on arbitrary coded joint patterns `JDat := Dat × List (List (ℕ × ℕ × Bool))` (where `Dat` codes a finite list of order/sum/closed/one/ind/mul facts from `MainMeasExp`, and the second component codes a finite list of mover fact lists `(a, b, s)`).

Every claim below is **Lean-checked** in `LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec`:

1. **Faithful coding of `JPat` (`jpat`, `jcode`, `jpat_jcode`)** — *Lean-checked*:
   - `jpat (P : JDat) : JPat P.1.1` decodes any arbitrary `P : JDat` into a joint pattern (`patx P.1` together with in-range filtered mover lists `movx P.1.1 l`).
   - `jcode (P : JPat n) : JDat` encodes any `JPat n` into `JDat` with `jpat (jcode P) = P` (`jpat_jcode`).
2. **Primitive recursive closedness test (`closedJ_primrec`)** — *Lean-checked*:
   - `ClosedJ P` is a conjunction of five purely syntactic conditions on `P : JDat`:
     1. `SeedOrd P.1`: the seed positions (`a < P.1.1` with `HasClosed`, `HasInd`, and `HasOne P.1 a false`) carry an irreflexive, transitive, total-up-to-equivalence `<`-order in `P.1`, with explicit `false` `<`-facts between equivalent seed positions.
     2. `AllBuilt P.1`: iterating deterministic syntactic term extraction `tstage P.1` for `P.1.1` rounds (starting from `0` via `HasSum a a a`, `1` via `HasOne a true`, seeds via `seedRank P.1 a`, and closing under `mul` and `sum` facts in `P.1`) assigns a canonical normal-form term `Tm ℕ` to every position `a < P.1.1` (`termsOf P.1`).
     3. `IsCp P.1 (termsOf P.1)`: every fact in `P.1` holds for the extracted canonical terms (using `MainMeasExp.isCp_primrec`).
     4. `MainMeasBoth.Closed (seedData P)`: the projected seed-and-mover pattern `seedData P : Data` passes the existing primitive recursive `MainMeasBoth.Closed` test.
     5. `MovsSent P`: every in-range mover fact `(a, b, s)` in every mover list of `P.2` satisfies `SentN`, meaning all seeds occurring in `(termsOf P.1)[a]` are mapped by `seedPairs P.1 l`, and renaming `(termsOf P.1)[a]` by that seed map yields a term with the same normal form as `(termsOf P.1)[b]` iff `s = true`.
   - Theorem `closedJ_primrec : PrimrecPred ClosedJ`.
3. **Occurrence and least-ordinal characterization for all `ClosedJ` patterns** — *Lean-checked*:
   - `closedJ_copy`: for `ClosedJ P` and any linear order `J`, `JCop r h (jpat P) (ptrJ r h P hord ρ)` holds iff `Ext (rel (seedData P)) ρ` (for strict-monotone `ρ : Fin (seedCount P.1) → J`).
   - `closedJ_along`: for `ClosedJ P` and any ordinal `α`, `JAlong r h α (jpat P) ↔ Along α (rel (seedData P))`.
   - `closedJ_least`: for `ClosedJ P`, `Least α (rel (seedData P))` implies `JAlong r h α (jpat P)` and `∀ β < α, ¬ JAlong r h β (jpat P)`.
   - `closedJ_high`: for `ClosedJ P` and `ω ^ ω ≤ α`, `JAlong r h α (jpat P)`.
   - `closedJ_occA` & `closedJ_occA_primrec`: for `ClosedJ P` and any `A : List ℕ`, `OccA A (seedData P) ↔ JAlong r h (sm Nat.cast A) (jpat P)`, and for each fixed `A`, `fun P : JDat => ClosedJ P ∧ OccA A (seedData P)` is `PrimrecPred`.
4. **Completeness with respect to `gen` and arbitrary `JPat` copies** — *Lean-checked*:
   - `gen_closedJ`: for any `D : Data` with `MainMeasBoth.Closed D`, any `v : List (Tm (Fin D.1))`, and `Pw N (v ++ sds D.1)`, the coded generated pattern satisfies `ClosedJ (jcode (gen r h D v N))`.
   - `closedJ_in`: every copy of any `JPat n` along any nonempty ordinal `α` embeds into a copy of a `ClosedJ` pattern containing it (via `gen_in` + `gen_closedJ`).

---

## 2. Scope, Strength & Honest Caveats

- **Strict superset of `gen` (not an exact syntactic characterization of `gen` outputs)**: `ClosedJ` accepts every `jcode (gen r h D v N)` (when `MainMeasBoth.Closed D` and `Pw N (v ++ sds D.1)`), and also accepts sparser or differently ordered fact lists that contain enough facts to reconstruct every point's normal-form term, order the seeds, pass `IsCp`, have `Closed (seedData P)`, and satisfy `MovsSent`. It does *not* require `P.1` to list all `ty r h N` facts up to a uniform bound `N`, nor does it reject redundant facts or duplicate indices representing the same term.
- **Exactness of `JAlong` and `OccA`**: Despite being broader than `gen`, every `ClosedJ` pattern satisfies the *exact* same seed-reduction theorems (`closedJ_along`, `closedJ_least`, `closedJ_high`, `closedJ_occA`) as `gen`, because `SeedOrd ∧ AllBuilt ∧ IsCp ∧ Closed (seedData P) ∧ MovsSent` is already strong enough to force unique canonical term reconstruction (`termsOf_sound`) and functional seed movers (`gaps_functional`).
- **Parameterization of `closedJ_occA_primrec`**: Just as in `MainMeasBoth.occA_primrec`, `closedJ_occA_primrec (A : List ℕ)` proves `PrimrecPred` for each fixed `A : List ℕ` (unary predicate on `JDat`), matching the existing repository API.

---

## 3. Verbatim `#print axioms` Output

From `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasBothClosedPrimrec.lean`:

```text
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_primrec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_occA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_occA_primrec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.gen_closedJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_in' depends on axioms: [propext, Classical.choice, Quot.sound]
```
