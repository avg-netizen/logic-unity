# I-1: successor-stem blocks and a strict extension of the L(1) reader

2026-12-14. Completed proof continuation of A-R1031 and `I1-COMPARE-COPYFOREST-draft.md`.

## Result

The successor-stem evaluation law and A-R1031's explicit rejected call are resolved. The transfinite block evaluator now carries calibrated bases up to one derivative, and a new executable reader accepts the concrete literal root `root u₁` that A-R1031 proved outside `InW`. The reader also accepts the general same-stem successor-tail constructor, preserves every old `InW` reading, and compares the exact Candidate A ranks of all accepted literal roots.

This result extends the computable comparison fragment. It does not establish closure of the fragment under every call, comparison for all literal Candidate A terms below L(1), or an upper bound for gain 2.

## Deliverables

* `lean/LogicUnity/CrossRepo/DeepTermSuccessorStem.lean`: 183 lines; transfinite base, block, and unit laws.
* `lean/LogicUnity/CrossRepo/DeepTermSuccessorStemCompare.lean`: 268 lines; executable two-entry readout, source admission, exact rank comparison, strict extension, and L(1) bound.
* `lean/LogicUnity/CrossRepo/DeepTermSuccessorStemAudit.lean`: enforced transitive axiom audit, one typed strict-extension example, and four guarded executable checks.

All three are new files. Existing Claude modules are unchanged.

## 1. Exact successor-stage law

In namespace `LogicUnity.CrossRepo.DeepTermSuccessorStem`:

```lean
theorem deriv_Lv_D_succ {β : O} (nl : ¬ IsSuccLimit β)
    (c : Calibrates h g) (a : O) :
    deriv (Lv (D β) h (a+1)) = Sec (1+β) h (a+1)
```

The non-limit hypothesis on β is essential to the proof and is retained in the public interface. At a limit depth β, the already proved `DeepTermCompare7.Lv_D_limit` identifies the stage itself with `Sec β h a`; it supplies a different branch of the evaluation law.

The proof first obtains `deriv (D β h) = Sec (1+β) h 1` from A-R1031's exact fixed-point law. Transfinite induction then maintains

```lean
Lv (D β) h a = Sec (1+β) h a ∨
  deriv (Lv (D β) h a) = Sec (1+β) h a
```

(`Lv_D_base`). Positive sections absorb the one-derivative difference by `DeepTermCompare7.sec_deriv`. At limits, `Lv_D_eq_sec` gives actual equality. This supplies the successor-stage law without assuming a new fixed-point or comparison principle.

## 2. The general transfinite base calculus

The existing `VeblenLink.Base Φ g` is reused. It says either that g calibrates an epsilon base f with `f = Φ ∨ deriv f = Φ`, or that g is the least-next-range operator for Φ. `EpsilonBase Φ` is a separate hypothesis of the following laws.

```lean
theorem block (hΦ : EpsilonBase Φ) (H : Base Φ g)
    {γ a : O} (hγ : 1 ≤ γ) (ha : a ≠ 0) :
    Base (Sec γ Φ a) (it (lit γ) a g)
```

The position γ is any positive ordinal, and the repetition count a is any positive ordinal. In particular, both may be successors. This is the transfinite version of the finite `VeblenLink.block` requested in A-R1031.

Two stronger readout cases are proved:

```lean
theorem block_limit (hΦ : EpsilonBase Φ) (H : Base Φ g)
    {γ a : O} (hγ : 1 ≤ γ) (ha : IsSuccLimit a) :
    NextRange (Sec γ Φ a) (it (lit γ) a g)

theorem block_limit_stem (hΦ : EpsilonBase Φ) (H : Base Φ g)
    {γ a : O} (hγ : IsSuccLimit γ) (ha : a ≠ 0) :
    NextRange (Sec γ Φ a) (it (lit γ) a g)
```

The unit laws read the owner parameter x exactly:

```lean
theorem unit_succ (hΦ : EpsilonBase Φ) (H : Base Φ g) (q x : O) :
    IsLeast {z : O | x < z ∧ z ∈ Set.range (Sec q Φ (ω ^ ω ^ x))}
      (lit (q+1) g x)

theorem unit_limit (hΦ : EpsilonBase Φ) (H : Base Φ g)
    {γ : O} (hγ : IsSuccLimit γ) :
    NextRange (Sec γ Φ 1) (lit γ g)
```

The successor law includes q = 0. The separate lemma `sec_base_infinite` handles position zero by Veblen rebasing and absorption of the leading 1 into its infinite coefficient. `epsilonBase_sec` keeps the hypotheses available after every block.

## 3. Executable readout and source comparator

In namespace `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare`, let `tev` be the existing transfinite code evaluator. The computable list

```lean
successorK q a x = [(plus q one, a), (q, power (power x))]
```

has strictly decreasing positions. `successorK_ok` proves the existing `KOK` predicate from Good q, Good a, a nonzero, and Good x. `repeatCode q a x` is the existing `nextK` applied to this list and x. Its exact specification is

```lean
theorem repeatCode_spec {q a x : TC}
    (hq : q.Good) (ha : a.Good) (ha0 : a ≠ .zero) (hx : x.Good) :
    (repeatCode q a x).Good ∧
      tev (repeatCode q a x) =
        lit (tev q + 1)
          (it (lit (tev q + 1)) (tev a) (action 0)) (tev x)
```

Thus the arbitrary positive coded repetition block has section `Sec (q+1) F a`, and the final successor stem reads the least value of `Sec q (Sec (q+1) F a) (ω^(ω^x))` above x. This is an executable normalization law, not merely a comparison of abstract ordinal expressions.

`readTail l b x` connects this law to actual `DeepItems` syntax. It recognizes a nonempty prefix forest whose `nfV` marker certificate has successor stem `g₀+(m+1)`, followed by a chain body with the same stem and value zero. Its count code A can be any count admitted by that prefix certificate. No bound on the number of preceding markers is imposed. `readTail_spec` proves equality with `(Term.mark l b).eval.op (tev x)`.

The new `nfS` reader retains every `nfW` reading and adds this successor-tail case over an admitted owner, plus enclosing nodes. The key source constructor theorem is

```lean
theorem tail_inS {i : Items} {l : Forest} {b : Body}
    {g0 A lv : TC} {m cnt : ℕ}
    (hi : InS i = true)
    (hl : (nfV l).mc = some (g0, m+1, A, cnt, lv))
    (hb : (nfV b).ch = some (g0, m+1, .zero)) :
    InS (Term.unit i (.mark l b)) = true
```

`InS` and `cmpS` are executable functions of the original source terms. The central contracts are

```lean
theorem nfS_spec : ∀ {z} (t : Term z) {c : TC},
    nfS t = some c → c.Good ∧ tev c = t.eval.val

theorem cmpS_rank {t u : Roots}
    (ht : InS t = true) (hu : InS u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) :
    cmpS t u = compare α β
```

The rank comparison refers to the original literal rows of the terms. `nfS_of_nfW` proves preservation of the exact old normal form, not just preservation of acceptance. `inW_inS` follows. Every admitted value and literal-root rank is below `longMinimum 1`, by `value_lt_L1` and `rank_lt_L1`.

## 4. A-R1031's explicit call obstruction is inside

A-R1031 defines `C₁` with stem `lit (ω+1)`, `u₀` with a leaf marker over C₁, and `u₁ = unit nil (mark (mark nil C₁) C₁)`. It proves `TermCall (root u₀) (root u₁)` and rejects `root u₁` from `InW`.

The new `u₁_inS` and `root_u₁_inS` accept these two-marker successor states. The theorem

```lean
theorem strict_extension :
    ∃ t : Roots, InS t = true ∧ InW t = false
```

uses `root u₁` as witness. The executable comparison of `root u₁` with `root u₀` returns `Ordering.lt`, as expected for this call.

The full mixed-block source parser is still narrower than the semantic `block` theorem. The new branch requires a same-stem prefix certificate. Arbitrary decreasing sequences mixing successor and limit stems need an additional source-state parser that retains the `Base` invariant. General call closure and threshold-tail/tape evaluation have not been proved here.

## 5. Exact relation to gain 2 and the remaining naturality input

The new laws do not discharge A-R1028's atom-domination/naturality condition. Their semantic domain is calibrated normal maps `O → O`, with exact `DeepItems.eval` values. A-R1028's condition is a hereditary comparison of `Gain2BodyForest.sem` at arbitrary base types, especially at the changed base `PN X`, with diagonal frame atoms. No transport between those semantics is present in these new modules.

The concrete remaining inputs already exposed by the published move reductions are:

* `Gain2BodyForest.mark0_le` needs a `Le (pnBase S) 2` bound from `sem Atm L n none (PN X) (pnBase S) 2 (P (pnBase S) 1) (P (pnBase S) 0)` to the innermost atom `Atm (PN X) (pnBase S) (n-1) 1 (P (pnBase S) 0)`.
* `Gain2BodyForest.copy_le` needs the corresponding `Le (pnBase S) 3` bound from the material evaluated at level 3 over `PN X` to `cstep Atm S n`.
* `reqLeaf_le` needs the material domination uniformly at every level and argument. `Gain2BodyUniform.Ch_uniform` supplies the constant-atom nil/node/req case on ordinal finite types, but not units/forests/bodies with their own diagonal atoms.

A finite ordinal readout of L supplies a candidate iteration count. It does not prove that the same material at `PN X` is bounded by uniform iteration with that count. That is the missing (N) transport, followed by the published grammar/lift/descendant plumbing. The unconditional A-R1029 theorem `Wd_lt_gain_two` remains the current gain-2 bound; no new upper bound or exact gain-2 value is claimed.

## 6. Verification and provenance

All three new modules were freshly rebuilt with `/tmp/check-rn-boundary-one-20261214.py` and pinned Lean 4.32.0-rc1. The helper writes to a separate boundary overlay and guards every output against writing through a dependency symlink. The final logs contain no errors or warnings.

The enforced audit checked 87 declarations across the two new namespaces, including 61 theorems (generated equations included) and 30 explicitly required public theorem interfaces. Its namespace scan normalizes private names and includes generated declarations. It rejects declared axioms and rejects any transitive dependency outside `propext`, `Classical.choice`, and `Quot.sound`. All checks passed.

The four bounded executable results are enforced with #guard_msgs, in order: `true` for `InS u₁`, `false` for `InW u₁`, `true` for `InS (root u₁)`, and `Ordering.lt` for `cmpS (root u₁) (root u₀)`. All proofs use the kernel; the source scan contains no `sorry`, `native_decide`, or new axiom/constant declaration.

Dependencies copied into the continuation were byte-checked against their Git blob hashes at published commit `6cb44acc86c81eaf0121fc7db5efe9e443de31b5` before copying. Existing differing destinations would have been preserved and stopped the copy. Verified blobs:

| Dependency | Git blob SHA |
| --- | --- |
| DeepTermCompare7Fix | `9fa6fa9fcc689933d133ee923db8d1184d50b785` |
| DeepTermCompare7Stem | `8ad1156e107e48576eec9d03bfb04f165aa5dbd5` |
| VeblenLinkBlocks | `609c37e7d6a0de0388f81443c1a04957dfb8db34` |
| DeepTermCompare7NextK | `cb2c8f683dea2318e997f01225ab56e0e895d511` |
| DeepTermCompare7Blocks | `6d854bf088c9baca438d65a57af61aff769b64dd` |

The [persistent verification receipt](../../../lean/verification/results/deep-successor-stem-20261214.json) records final source hashes, compiler output, source-unchanged checks, and reproduction commands. The original checkout and upstream dependency projects were read-only; publication uses the shared continuation branch.
