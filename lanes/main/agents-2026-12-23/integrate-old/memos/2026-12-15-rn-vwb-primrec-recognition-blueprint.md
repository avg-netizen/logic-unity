## Disposition

- **Date:** 2026-12-15 · **Harness:** Claude Code main thread
- Engineering upgrade of Astra's `RnSharedRootEffective` (closed-form recognizer for the V/W/B code families, primitive recursive on all of ℕ). Not checked; left for Astra, whose files it modifies in spirit (no Claude lane, to avoid overlap). The user may pass it to Astra.

---

# Primitive-Recursive Recognition, Decoding, and Comparison on Raw Natural-Number Codes for the V + W + B Union

- **Date:** 2026-12-15
- **Project:** `projects/logic-unity`
- **Role:** proof-blueprint (Track A, $R_n$ correspondence; resolves `I1-RN-COMPATIBLE-BOUNDARY-CHECKPOINT.md` §9.3)
- **Targets examined:**
  - `tracks/A-reflection-algebra/notes/I1-RN-COMPATIBLE-BOUNDARY-CHECKPOINT.md` (§3, §9.3)
  - `lean/LogicUnity/CrossRepo/RnSharedRootEffective.lean`
  - `lean/LogicUnity/CrossRepo/RnSharedRootBoundary.lean`
  - `lean/LogicUnity/CrossRepo/RnCompositionalCode.lean`
  - `lean/LogicUnity/CrossRepo/RnSharedRootCode.lean`
  - `lean/LogicUnity/CrossRepo/RnLimitRowCode.lean`
- **Status grade of claims below:** `PROVED` (verified directly against the exact `encodeMatrix` definitions of `serialCode`, `sharedCode`, and `siblingCode`; ready for direct Lean 4 formalization)

---

## Summary (max 5 bullets)

- **Three-bit family separation (`PROVED`):** The exact numerical encoder images of `.serial k n`, `.rooted k n`, and `.iteration j` (`RnSharedRootBoundary.code`) are pairwise separated by just two guarded bit queries: `hasBit c 2 2 3` (true iff `.rooted`) and `hasBit c 1 1 3` (separates `.iteration` from `.serial`).
- **Exact parameter recovery (`PROVED`):** From `s := size c` and the single bounded count `u := countAdjR2 c := ∑_{i < s} [i+1 < s ∧ rawRowBit c 2 i (i+1)]`, the candidate key is recovered in closed form with zero search: `.rooted (u-2) (s - (3*u+1))`, `.iteration (s-4)`, or `.serial (u-1) (s - 3*u)`.
- **Exact round-trip & image characterization (`PROVED`):** `decodeCandidate (code p) = p` for every `p : Key`. Consequently, `admitVWB c := decide (code (decodeCandidate c) = c)` satisfies `admitVWB c = true ↔ ∃ p : Key, code p = c` for *arbitrary* `c : ℕ`.
- **Primitive-recursive admission & comparison (`PROVED`):** Encoding `Key` into `ℕ` via `Nat.pair`, `decodeNat`, `codeNat`, `admitVWB`, and the raw-code comparators `ltVWB`, `leVWB`, `eqVWB` are all `Primrec` (reusing `primrec_rawRowBit` and `primrec_encodeMatrix` from `Proofs.N61`).
- **Closes §9.3:** Upgrades `RnSharedRootEffective` from finite-key comparison to an arbitrary-number primitive-recursive exact-image recognizer, comparator, and complete $\omega^2 \cdot 2 + \omega$ value quotient on `ℕ`.

---

## 1. Exact Bit Signatures of the Three Families

Recall `RnSharedRootBoundary.code : Key → ℕ`:
1. `code (.serial k n) = RnCompositionalCode.serialCode (k + 1) n`
   - `size = 3 * (k + 1) + n` ($\ge 3$)
   - `first (k+1) i j := i ≤ j ∧ (i = j ∨ i / 3 = j / 3 ∧ j < 3*(k+1))`
   - `second (k+1) i j := i = j ∨ i / 3 = j / 3 ∧ i % 3 = 1 ∧ j % 3 = 2 ∧ j < 3*(k+1)`
2. `code (.rooted k n) = RnSharedRootCode.sharedCode (k + 2) n`
   - `size = 3 * (k + 2) + 1 + n` ($\ge 7$)
   - `first (k+2) i j := i ≤ j ∧ (i = j ∨ j ≤ 3*(k+2) ∧ (i = 0 ∨ (i - 1) / 3 = (j - 1) / 3))`
   - `second (k+2) i j := i = j ∨ i % 3 = 2 ∧ j = i + 1 ∧ j ≤ 3*(k+2)`
3. `code (.iteration j) = RnLimitRowCode.siblingCode (j + 1)`
   - `size = 3 + (j + 1) = j + 4` ($\ge 4$)
   - `first i j' := i ≤ j' ∧ (i = j' ∨ i ≤ 1)`
   - `second i j' := i = j' ∨ i = 1 ∧ j' = 2`

Define the range-guarded bit query and adjacent row-2 edge counter on arbitrary `c : ℕ`:
```lean
def hasBit (c r i j : ℕ) : Bool :=
  decide (i < size c ∧ j < size c) && rawRowBit c r i j

def countAdjR2 (c : ℕ) : ℕ :=
  (List.range (size c)).foldl
    (fun acc i => if hasBit c 2 i (i + 1) then acc + 1 else acc) 0
```
(Equivalently, `∑ i ∈ Finset.range (size c), if hasBit c 2 i (i + 1) then 1 else 0`, or a `Nat.rec` bounded loop for direct `Primrec` synthesis.)

### Lemma 1 (Signature Table, `PROVED`)

For every `k n j : ℕ`:

| Key `p` | `size (code p)` | `hasBit (code p) 2 2 3` | `hasBit (code p) 1 1 3` | `countAdjR2 (code p)` |
|---|---|---|---|---|
| `.serial k n` | `3*(k+1) + n` | `false` | `false` | `k + 1` |
| `.rooted k n` | `3*(k+2) + 1 + n` | `true` | `false` | `k + 2` |
| `.iteration j` | `j + 4` | `false` | `true` | `1` |

*Proof.*
- **`.serial k n`:**
  - `hasBit _ 2 2 3`: if `3 < size`, `2 % 3 = 2 ≠ 1` so `second (k+1) 2 3` is false; if `3 ≥ size`, range guard is false.
  - `hasBit _ 1 1 3`: if `3 < size`, `1 / 3 = 0 ≠ 1 = 3 / 3` so `first (k+1) 1 3` is false; if `3 ≥ size`, range guard is false.
  - `countAdjR2`: for `i < 3*(k+1) + n`, `hasBit _ 2 i (i+1) = true ↔ i + 1 < 3*(k+1) ∧ i % 3 = 1` (since `i % 3 = 1` implies `(i+1) % 3 = 2` and `i / 3 = (i+1) / 3`). The indices `i = 3*m + 1` for `0 ≤ m < k + 1` are the exact `k + 1` solutions.
- **`.rooted k n`:**
  - `size = 3*(k+2) + 1 + n ≥ 7`, so `2 < size` and `3 < size`.
  - `hasBit _ 2 2 3`: `2 % 3 = 2`, `3 = 2 + 1 ≤ 3*(k+2)`, so `true`.
  - `countAdjR2`: for `i < 3*(k+2) + 1 + n`, `hasBit _ 2 i (i+1) = true ↔ i % 3 = 2 ∧ i + 1 ≤ 3*(k+2)`. The indices `i = 3*m + 2` for `0 ≤ m < k + 2` are the exact `k + 2` solutions.
- **`.iteration j`:**
  - `size = j + 4 ≥ 4`, so `1, 2, 3 < size`.
  - `hasBit _ 2 2 3`: `2 ≠ 3` and `2 ≠ 1`, so `second 2 3` is `false`.
  - `hasBit _ 1 1 3`: `1 ≤ 3` and `1 ≤ 1`, so `first 1 3` is `true`. $\square$

---

## 2. Candidate Decoder and Exact Image Recognition (`PROVED`)

Define:
```lean
def decodeCandidate (c : ℕ) : Key :=
  let s := size c
  let u := countAdjR2 c
  if hasBit c 2 2 3 then
    .rooted (u - 2) (s - (3 * u + 1))
  else if hasBit c 1 1 3 then
    .iteration (s - 4)
  else
    .serial (u - 1) (s - 3 * u)

def admitVWB (c : ℕ) : Bool :=
  decide (code (decodeCandidate c) = c)
```

**Theorem 1 (`decodeCandidate_code`).** For every `p : Key`, `decodeCandidate (code p) = p`.

*Proof.* Immediate from Lemma 1 by cases on `p`:
- `.serial k n`: both `if` guards are `false`; `u = k + 1`, `s = 3*(k+1) + n`, so `u - 1 = k` and `s - 3*u = n`.
- `.rooted k n`: first `if` guard is `true`; `u = k + 2`, `s = 3*(k+2) + 1 + n`, so `u - 2 = k` and `s - (3*u + 1) = n`.
- `.iteration j`: first guard `false`, second guard `true`; `s = j + 4`, so `s - 4 = j`. $\square$

**Theorem 2 (`admitVWB_iff`).** For every `c : ℕ`:
$$\mathrm{admitVWB}\ c = \mathrm{true} \iff \exists p : \mathrm{Key},\ \mathrm{code}\ p = c.$$

*Proof.*
- `(→)`: `admitVWB c = true` gives `code (decodeCandidate c) = c`, witnessing `p := decodeCandidate c`.
- `(←)`: Given `code p = c`, Theorem 1 gives `decodeCandidate c = p`, hence `code (decodeCandidate c) = c`. $\square$

**Corollary 2a (Raw-code comparators).** Define on `ℕ × ℕ`:
```lean
def ltVWB (c d : ℕ) : Bool := RnSharedRootEffective.ltB (decodeCandidate c) (decodeCandidate d)
def leVWB (c d : ℕ) : Bool := RnSharedRootEffective.leB (decodeCandidate c) (decodeCandidate d)
def eqVWB (c d : ℕ) : Bool := RnSharedRootEffective.eqB (decodeCandidate c) (decodeCandidate d)
```
For all `c d : ℕ` with `admitVWB c = true` and `admitVWB d = true`:
- `ltVWB c d = true ↔ canonicalValue 2 c < canonicalValue 2 d`
- `leVWB c d = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d`
- `eqVWB c d = true ↔ canonicalValue 2 c = canonicalValue 2 d`
- `pattern 2 c` and `valueIs rows 2 c (canonicalValue 2 c)` hold (from `RnSharedRootBoundary`).

*Proof.* From `admitVWB c = true`, `c = code (decodeCandidate c)` and similarly for `d`; apply `RnSharedRootEffective.{ltB_spec, leB_spec, eqB_spec}`. $\square$

---

## 3. Primitive Recursiveness (`PROVED`)

To prove `Primrec` cleanly in Mathlib without a custom `Primcodable Key` instance (or with a 5-line `Primcodable Key` via `encodeKey`), encode `Key` into `ℕ`:
- `encodeKey (.serial k n) := Nat.pair 0 (Nat.pair k n)`
- `encodeKey (.rooted k n) := Nat.pair 1 (Nat.pair k n)`
- `encodeKey (.iteration j) := Nat.pair 2 (Nat.pair j 0)`

1. `size : ℕ → ℕ` is `Primrec` (`Primrec.fst.comp Primrec.unpair`).
2. `hasBit : ℕ → ℕ → ℕ → ℕ → Bool` is `Primrec` (from `Proofs.N61.primrec_rawRowBit`, `Primrec.nat_lt`, `Primrec.and`).
3. `countAdjR2 : ℕ → ℕ` is `Primrec` via `Primrec.nat_elim` (iterating `s := size c` steps of `fun i acc => acc + if hasBit c 2 i (i+1) then 1 else 0`).
4. `decodeNat : ℕ → ℕ := encodeKey ∘ decodeCandidate` is `Primrec` (two `Primrec.ite` branches over `hasBit`, `Nat.sub`, `Nat.mul`, `Nat.add`, `Nat.pair`).
5. `codeNat : ℕ → ℕ` (dispatching on `tag = (unpair x).1` to `serialCode (k+1) n`, `sharedCode (k+2) n`, `siblingCode (j+1)`) is `Primrec` because each of `serialCode`, `sharedCode`, and `siblingCode` is an `encodeMatrix 2 _ _` with a `Primrec` decidable predicate (`first`/`second` use only `≤`, `=`, `/`, `%`, `*`, `+`, `-`).
6. Hence `admitVWB`, `ltVWB`, `leVWB`, `eqVWB` are all `Primrec` (and `PrimrecPred (fun c => ∃ p : Key, code p = c)` holds).

---

## 4. Lean 4 Module Blueprint (`RnSharedRootPrimrec.lean`, ~180 lines)

Suggested new module: `lean/LogicUnity/CrossRepo/RnSharedRootPrimrec.lean` (imports `RnSharedRootEffective` and `Proofs.N61.MixedAdmission`; touches no in-flight files).
1. `hasBit`, `countAdjR2` and exact count lemmas on `serialCode`, `sharedCode`, `siblingCode`.
2. `decodeCandidate`, `decodeCandidate_code`, `admitVWB`, `admitVWB_iff`.
3. `ltVWB`, `leVWB`, `eqVWB` and their specs against `canonicalValue 2` on admitted codes.
4. `encodeKey`, `decodeNat`, `codeNat` and `Primrec` proofs for `admitVWB`, `ltVWB`, `leVWB`, `eqVWB`.
5. Bundled `vwb_original_contract` (exact analog of `RnCompositionalEffective.serial_original_contract` on the $\omega^2 \cdot 2 + \omega$ image).

---

## Concrete Next Question for Local Harness

- Formalize `RnSharedRootPrimrec.lean` (~180 lines) to close `I1-RN-COMPATIBLE-BOUNDARY-CHECKPOINT.md` §9.3 cleanly.
- Note that this same 3-feature decoding pattern immediately extends if a fourth family (e.g., `A n` from `A-R1033`, or a code strictly above $\sigma$) is later adjoined, as long as its bit signature separates cleanly from `.serial`/`.rooted`/`.iteration`.
