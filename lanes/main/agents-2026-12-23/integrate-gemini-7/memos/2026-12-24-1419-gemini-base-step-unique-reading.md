# Row 23 (`BLOCKED-OPUS56.md`): Unique Reading Over a Base Step Without "First Row Begins with 3"

- **Date:** 2026-12-24
- **Agent:** Gemini
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1419-gemini-base-step-unique-reading.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiWeakBaseAnyStep.lean` (`LogicUnity.CrossRepo.GeminiWeakBaseAnyStep`, namespace `LogicUnity.CrossRepo.WeakBase.AnyStep`)

## Summary & Answer

**Answer:** **No** — the condition "the first row begins with 3" (`S.fst : ∀ j, fe (nth (S.T j) 0) = thr` in `LogicUnity.CrossRepo.WeakBase.Bat.Base`) is **not needed** for unique reading of Mixed tapes over a base step `S` of constant nonzero row count in every model of `RCA₀`, nor for its order, well-order, base-change, and ε₀-embedding consequences. **(Lean-checked)**

In `LogicUnity.CrossRepo.WeakBase.AnyStep`, we define `Base0 𝔐` by dropping `fst` from `Bat.Base 𝔐` (keeping only `T`, `fn`, `len : ∀ j, leng (T j) = leng (T 0)`, `ne : leng (T 0) ≠ 0`, and `wt : ∀ j, nu 4 ≤ j → Wt (T j)`), and prove all of the following inside every model `𝔐` of `RCA₀` using only `Sig0` / `Π⁰₁` induction:

| Claim | Theorem in `LogicUnity.CrossRepo.WeakBase.AnyStep` | Grade |
|---|---|---|
| `RR S k p` has unique reading over any `Base0 𝔐` (`RR S k p = RR S l q → k = l ∧ p = q`) | `unique_reading` | **Lean-checked** |
| Tape-level part equivalence (`prt S (RR S k p) (RR S l q) ↔ k = l ∧ Part p q`) | `prt_iff` | **Lean-checked** |
| Tape order matches tree/part order on Mixed tapes (`tLt S (RR S k p) (RR S l q) ↔ ...`) | `tLt_prt` | **Lean-checked** |
| Strict linear order on `Tp S` | `tp_lin` | **Lean-checked** |
| Every nonempty `𝔐`-set of `Tp S` tapes has a `tLt S`-least element (well-ordering in `RCA₀`) | `tp_wo` | **Lean-checked** |
| Base-change preservation of `Tp` and `tLt` (`Base0` to `Base0`) | `change` | **Lean-checked** |
| Base-change reflection of well-ordering (`carry`) | `carry` | **Lean-checked** |
| Standard `Bat.Base 𝔐` embeds into `Base0 𝔐` with identical `Tb`, `mvR`, `RR`, and `prt` | `prt_ofBase` | **Lean-checked** |
| Order-preserving embedding of ε₀ (`eps`) into `Tp S` | `tp_eps` | **Lean-checked** |
| `Bat`'s intermediate lemma `NB` ("no proper prefix `RR S c a` of `RR S c' a'` is followed by a `Bad` row") is **false** without `S.fst` | Counterexample below | **Hand proof** |

## Why `Bat`'s Proof Fails Without `S.fst` (Hand Proof)

In `LogicUnity.CrossRepo.RoadWeakBaseBatRead`, `S.fst` is used in three places:
1. To prove `NB` (`cut` / `nb_all`): if `RR S c a` is a proper prefix of `RR S c' a'`, the immediately following row cannot be `Bad` (because every `Lb` block starts with `Tb`, whose row 0 had `fe = thr ≠ 0`).
2. To prove `kid_thr` inside `blocks`: a kid cannot overlap the start of a link block because the link block begins with `fe = thr`.
3. To align cutpoints when splitting two suffixes of the same tape.

Without `S.fst`, `NB` is **literally false** **(hand proof)**: if `S.T j` starts at index `0` with a `Bad` row (for example, a row whose first entry is `0`, which is permitted by `Wt (S.T j)` when `j ≥ 4` or unrestricted for `j < 4`), then `fac = RR S 0 0` is a proper prefix of `RR S 0 (mov 0 0 [] [])`, and the row immediately after `fac` is row `0` of `Lb S 0 fac fac (slo fac)`, which is row `0` of `Tb S ...`, i.e., a `Bad` row.

## How `GeminiWeakBaseAnyStep.lean` Eliminates `S.fst` (Lean-Checked)

Every step below is formalized and Lean-checked in `/srv/vault/_Inbox/gemini/logic-unity/GeminiWeakBaseAnyStep.lean` using only `RCA₀` primitives (`Sig0`, `Fn`, `rec_call`, `Π⁰₁` strong induction):

1. **Delayed anchor at `m₀ = leng (S.T 0)` (`Lb_anchor`, `Lb_after_m0`):**
   Even when row `0` of `Tb S j o` has arbitrary first entry, `Lb S k P Q o` is `Tb S (tbl S k) o ++ [row₁, row₂, ...]`, where `row₁` sits at exact index `m₀ = leng (S.T 0)` (by constant row count `S.len`). That row has `fe = thr` and third entry `th = o` (`Lb_anchor_fe`, `Lb_anchor_th`). Moreover, every row at index `t ≥ m₀` inside `Lb S k P Q o` with `fe = thr` has `th = o` (`Lb_after_m0`).

2. **Bounded-lookahead replacement for `NB` (`bad_wr_anchor`, `bad_anchor`):**
   Instead of forbidding `Bad` rows after prefixes (`NB`), we prove `bad_anchor`: every `Bad` row at index `n > 0` in `RR S k p` is followed within `m₀` rows by a row with `fe = thr`. This is tracked via `BadAnc` and `Ks0` (replacing `NB`, `cut`, and `nb_all`).

3. **Explicit cutpoint-list suffix certificate (`GoodSuf S s X c`, `no_shift`, `mkC`, `wr_split`):**
   A suffix `X` starting at tape offset `s` is certified by `GoodSuf S s X c`, where `c` is an explicit list of positive block lengths (`> m₀`) summing to `leng X` such that within each block `i`, the anchor at `offset_i + m₀` has `fe = thr` and `th = s + offset_i`, and every `fe = thr` row in `[offset_i + m₀, offset_{i+1})` has `th = s + offset_i`.
   - `GoodSuf` is purely `Sig0` (`sig_good`).
   - `no_shift` proves that two `GoodSuf`-certified suffixes of the same tape cannot have misaligned first blocks if one starts with a link block.
   - `mkC` (defined via `rec_call`) and `wr_split` split any `wr` block into its leading link blocks plus tail while producing the `GoodSuf` certificate `c`.

4. **Replacing `kid_thr` in `blocks` (`eact_up_not_between`, `tot_tak_lt`):**
   When comparing a kid block against a link block inside `blocks`, instead of using `fe (nth L 0) = thr`, we use the monotonic jump structure of `eact` (`eact_up_not_between`) and prefix-sum bounds (`tot_tak_lt`) together with `wr_split` and `no_shift`.

5. **Distinguishing shifted links at equal level (`bas0`, `rel_ne_self_hi`):**
   In `bas0` (and the `l = c` branch of `no_other_n`), comparing `tup o W (Lb S k P Q o)` against `Lb S k P' Q' (o + W)` reads the 4th entry `ff` at index `tbl S k + 4 + leng P`: in the former it equals `k' = (o + W) + tbl S k`, whereas in the latter it is strictly different by `rel_ne_self_hi`.

6. **Completion (`move_eq`, `no_other_n`, `base_eq`, `unique_reading`, and order layer):**
   With `Beg` carrying `GoodSuf` certificates for `X` and `Y`, `no_other_n`, `base_eq`, and `unique_reading` go through by strong induction in `RCA₀`, and the full order/well-order/base-change layer (`prt_iff`, `tLt_prt`, `tp_lin`, `tp_wo`, `change`, `carry`, `prt_ofBase`, `tp_eps`) follows directly.

## Verification & `#print axioms` Output

Compiled cleanly with zero errors and zero warnings via:
```
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWeakBaseAnyStep.lean
```

Exact verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.WeakBase.AnyStep.unique_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.prt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.tp_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.tp_wo' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.change' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.carry' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.tp_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.prt_ofBase' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide`, or custom axioms appear anywhere in the file.

## Scope & Plain Caveats

- **Constant nonzero row count is still assumed:** `Base0 𝔐` retains `len : ∀ j, leng (T j) = leng (T 0)` and `ne : leng (T 0) ≠ 0` (matching the exact statement of Row 23: "over a base step of constant nonzero row count"). Whether `len` (constant row count across `j`) can also be dropped is not addressed here; `Lb_anchor` and `GoodSuf` rely on the uniform offset `m₀ = leng (S.T 0)`.
- **Class-level `Tp` / `tLt`:** As in `RoadWeakBaseBatOrd`, `Tp S` and `tLt S` are predicates/relations on `𝔐.N`, and `tp_wo` proves that every nonempty `𝔐`-set (`X ∈ 𝔐.S`) of `Tp S` elements has a `tLt S`-least element.
- **Downstream `BatBnd` / `BatSen` modules not ported here:** This file resolves the core Row 23 question (`unique_reading` and the `RoadWeakBaseBatOrd` order/well-order/base-change interface) over `Base0`. Porting downstream bound/sentence files (`RoadWeakBaseBatBnd`, `RoadWeakBaseBatSen`, etc.) to `Base0` is straightforward follow-up work once `Base0` is adopted in the repo.
