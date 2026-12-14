# I1 / Candidate A — values for the request grammar (continues A-R997)

2026-12-14 · draft · new files only: `lean/LogicUnity/CrossRepo/DeepRequestsValueStem.lean`, `DeepRequestsValue.lean`, `DeepRequestsValueItems.lean`, and this note.

Grades: **PROVED** means kernel-checked, with no `sorry` and no `native_decide`; every `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. **CONJECTURE** means a paper argument that has not been checked.

Build: `lake build LogicUnity.CrossRepo.DeepRequestsValueItems` (3,345 jobs; it pulls in the other two modules). None of the modules is added to `LogicUnity.lean`.

## Summary

- I formalized the A-R994 §4 valuation as `ev`, with base-indexed frame values. It reduces to DeepItems' `Term.eval` (PROVED).
- I proved the limit law through a copy head, using left-cancellation for `−s + val_s k` (PROVED).
- I did **not** construct a lawful valuation. The obstruction is the copy-leaf limit rule. Under the A-R994 valuation that law becomes exactly an identity between point-dependent chains and `deepStem (a+1)` (PROVED). The identity holds when the increment is constant (PROVED). The children of `block` have a non-constant increment.
- I argue (CONJECTURE, §3) that the identity fails for non-constant increments, and that the true value of gain 2 is not the A-R994 formula ω^ω^(deepStem S Δ 0 OM 0). It is probably strictly larger.
- So `Block.gain_two` is still conditional.

## 1. The valuation `ev` (PROVED: definitions and their basic properties)

`ev t ρ : Val` has three fields: `val : O → O`, `op`, and `stem`. Here `ρ : List O` lists the frame values, outermost first.

**Plain zones** (`roots`, `kids`, `items`):
- `val b` is the value on base `b`:
  - `val_b nil = b`
  - `val_b (node i k) = val_b i + ω^(val_0 k)`
  - `val_b (unit i l) = l.op (val_b i)`
  - `val_b (req c i k) = val_b i + ω^(val_{ρ[c]} k)`
  - `om` is as in DeepItems, but on base `b`.

**Forest** (outer frames `ρ`): `op s` reads the forest with the unit's frame equal to the point `s`, so the frames are `ρ ++ [s]`.
- Node and request children are read in `ρ ++ [s]`.
- `mark l b` has `op s = act_b (op_l) s`.
- `kf` has `op x = deepStem (ω^x) Δ 0 (action 0) x`.

**Body** (outer frames `ρ`):
- `val s` is the count at the point, and `act g s = it stem (ω^(val s)) g s`.
- The stem of `copy b k` is `pStem (incr k ρ) b.stem b.val`, where:
  - `pStem A S V g s = deepStem (A s) S (V s) g s`;
  - `incr k ρ s = val_s k − s` is the increment of the head's list on the point, which is A-R994's `−s + val_s k`.

PROVED:
- **`exps`.** Plain lists dominate their base, forest operators are expansive, and body stems raise.
- **`red`** (`DeepRequestsValueItems`). On every `omega`-free DeepItems term, and for every `ρ`, `ev ∘ emb` equals `Term.eval`. This covers:
  - the plain value at base 0;
  - the forest operator;
  - the body count, which is constant, and the stem.

  Under a copy head the embedded list of nodes has `val_b = b + k.eval.val` (`toItems_val`), so its increment is `k.eval.val` at every point (`incr_emb`).
- **Point-dependent stems** (`DeepRequestsValueStem`): `pStem_raises`, `pchain_raises`, `pStem_mono`, `pStem_strict`, and `pStem_approaches` (continuity in the first argument at a point).
- **Left-cancellation** (`sub_approaches`). If `s ≤ f m` and `f → a`, then `f m − s → a − s`. This proves the Gemini memo's §2.3 claim.
- **`deep_law`.** Suppose the list values converge at the point as base, `val_s (f m) → val_s k`. Then `act (copy b (f m)) g s → act (copy b k) g s`. This is the "limit law through a copy head".

## 2. The copy-leaf rule, read exactly (PROVED)

`copyLeaf_law_iff`: at every point `s`,

    act(rep (copy · k) (2^m) b) g s  →  act(copy b (node k nil)) g s
      ⟺  pchain (incr k ρ) S V (2^m−1) g s  →  deepStem (incr k ρ s + 1) S (V s) g s

Here `S = b.stem`, `V = b.val`, and

    pchain A S V 0 = pStem A S V,
    pchain A S V (n+1) = pStem A (pchain A S V n) 0.

Every inner head of the chain is read at its own point, with its own increment `A t`. Supporting lemmas:
- `rep_copy`: the chain children evaluate to `pchain`.
- `incr_leaf`: `incr (node k nil) = incr k + 1`. It uses `exps`.

`copyLeaf_law_const`: if `incr k ρ` and `b.val` are constant, the law holds (this is DeepItems' `approaches_succ`). `copyLeaf_law_emb` gives this on the embedded fragment.

## 3. Why the increment is point-dependent, and what that does (CONJECTURE)

**The increment really depends on the point.**
- A list under a copy head is based at the frame value. A unit there, such as `K'`, has value `l.op(s)`. For example, `incr (unit nil nil) s = ω^s`.
- `incr K' s = deepStem 1 Δ 0 (action 0) s − s`. This equals S at s = 0, and it is larger for s ≥ S.

**This is how the rows behave, not an artefact of `ev`.** Inner points arise only through forest operators evaluated above the owner. Those evaluations come from `unitLeaf` limits: `rep (unit · l) i` creates new units at the same level with the same forest `l`. A request or base in `l` names frames by absolute level. So in the copies it refers to the new unit, whose value is the new point. `Lim.raw` (A-R997) checks that the literal E does exactly this.

**This happens in `block`.**
- At the top, `mark l nil` materializes frame 0's list `nil` as a leaf, and `unitLeaf` then copies the forest `mark kf (copy nil …)` into new level-0 units with nonzero values.
- Copy heads frozen in that forest carry descendants of `K'`, which are based at frame 0. In those copies frame 0 is the new unit's value.

**Consequences.**
- Under `deepStem (a+1)` the chain iterates with the constant increment `a = A(s)`. The actual children are `pchain A`, which reads `A(t)` at inner points. When `A(t) > A(s)` there, `pchain` dominates `chain` pointwise: X evaluated at t ≥ 1 already exceeds the whole limit `deepStem (a+1)` at t.
- I expect `sup pchain > deepStem (a+1)`. Then the A-R994 valuation violates `Lawful.lim`, at the copy-leaf instance `copy nil (node (unit nil nil) nil)`, inside a unit under two root nodes.
- The same obstruction affects `markLeaf` whenever a marker body's count depends on the point. Such a count arises from a direct request to the innermost frame.
- What is missing for a proof:
  - monotonicity of `deepStem`/`it` in their transformer argument;
  - a strict separation.

**The move law is a separate matter.**
- It needs agreement only at actual frame values. `incr` at the actual point is all that the stem at that point reads at top level. So the req-leaf, unit0 and deep cases agree, as the Gemini memo checks on paper.
- Not formalized here. It needs a lift-invariance lemma, `ev (t.lift c δ) ρ' = ev t ρ` when ρ' extends ρ's first c entries; I expect this to go through with `getD`.

**What a lawful valuation needs (CONJECTURE).**
- A copy head's semantics must depend on the whole function t ↦ incr(t) of its frozen children, not on one ordinal.
- The successor clause must be `sup_n pchain` over the actual frozen predecessor, and the limit clause must be a pointwise supremum.
- No ordinal-indexed recursion of the `deepStem` kind can do this. The predecessor's behaviour at other points is not determined by `A(s)`, and the move law makes the active part's off-point values irrelevant. The natural carrier is a transformer indexed by point-dependent increments, built by recursion on the frozen term: functions of the frame, in the spirit of dilators.

## 4. Status of gain 2

- **PROVED:** `ev blockRoot` is well defined.
- **CONJECTURE:** under the A-R994 values, `ev blockRoot` reads ω^ω^(deepStem S Δ 0 OM 0). The Gemini memo's closed form `D_S(F₀)(0)` is for this quantity.
- **CONJECTURE (§3), conditional on monotonicity:** `ev` is sub-lawful. That is, moves preserve it and limits only undershoot. If so, gain 2 ≥ ω^ω^(deepStem S Δ 0 OM 0), with strict inequality expected. This would already improve on L(1) < gain 2 (A-R983).
- **Open:** the exact value. `Block.gain_two` remains conditional on a lawful valuation, and no lawful valuation is known.

## 5. Gemini memo (2026-12-14, `processed/…-gain2-referee-and-calibration.md`)

- (1) The req-owner rule check: noted. I did not rerun it.
- (2) Left-cancellation is now PROVED (`sub_approaches`, `deep_law`). The req-leaf and unit0 invariance under a nonzero base remain paper only.
- (3) `Calibrates F₀ (Delta OM)` was not attempted. It calibrates ev(blockRoot), which is a lower-bound candidate (§4), not the established value.

## 6. Next steps

1. Monotonicity of `it`/`deepStem` in the transformer argument over monotone expansive operators. Then prove `chain ≤ pchain`, which gives sub-lawfulness and the lower bound on gain 2.
2. A strict separation on `copy nil (node (unit nil nil) nil)`, which would refute A-R994's formula formally.
3. Lift invariance, then the move law for `ev`.
4. Design a point-functional semantics for copy heads (§3), which is the route to an exact value.
