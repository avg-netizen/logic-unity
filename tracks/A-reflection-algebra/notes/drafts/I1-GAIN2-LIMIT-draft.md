# I1 / Candidate A: the limit inequality for `ev`, and the unconditional gain-2 lower bound (continues A-R1002)

2026-12-14 · draft · Claude subagent (Lean) · new files only:
`lean/LogicUnity/CrossRepo/DeepRequestsLimit{Reg,Inv,}.lean` (197 + 204 + 327 lines) and this note.

Grades:
- **PROVED** means kernel-checked, with no `sorry` and no `native_decide`. Every `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
- **CONJECTURE** means a paper argument that has not been checked.

Build: `lake build LogicUnity.CrossRepo.DeepRequestsLimit` (4,062 jobs; it pulls in the other two new modules and `DeepRequestsBoundSep`). Nothing is added to `LogicUnity.lean`. No existing file was edited.

## Summary

1. **The limit inequality holds (PROVED).** `lim_le`: for every limit `Lim t f` of the request grammar, in every zone and for every frame stack, the value of `t` is at most the supremum of the values of its children `f (m+1)`. "Value" means the plain value at every base, the forest operator at every point, and the body action at every point on every regular operator. No scoping hypothesis (`Ok`) is needed. At the roots this is `ev_lim_le`, the hypothesis of `gain_two_ge_of_lim`.
2. **Gain 2, unconditionally (PROVED).**
   - `gain_two_ge`: `ω^ω^(deepStem S Δ 0 OM 0) ≤ gain 2`;
   - `long_lt_gain_two`: `L(1) < gain 2`, now through A-R994's formula.
3. **`ev` is a lower bound for every rank (PROVED).** `ev_subLawful` holds on all scoped root terms. So `ev_le_rank`: `t.Ok Top 0 → HasRankRaw t.rows α → ev t ≤ α`.
4. **The formula is not the rank at `t0` (PROVED).** `t0_ev_lt_rank`: at the copy-leaf instance `t0` of A-R1002, `ev t0 < rank t0`. This was conditional in A-R1002 (`t0_rank_gt`) and is now unconditional.
5. **No limit where the inequality fails.** None exists in the grammar (item 1). Both A-R1002 separations are overshoots (children above the parent), which is the harmless direction.

## 1. The regularity invariant (`DeepRequestsLimitReg`, `DeepRequestsLimitInv`, PROVED)

An operator `g` is **regular**, `Reg g`, when:
- it is monotone and expansive (`Good`);
- it at least doubles: `y + y ≤ g y`;
- its excess over the argument, `y ↦ g y − y`, is monotone.

`TReg T` means that `T` sends regular operators to regular operators.

**Key lemma (`hier_add_eq`).** From index 1 on, a hierarchy over a regular `g` is closed under `g` (`hier_closed`). It is therefore additively principal (`hier_principal`), so `s + Hier g c s = Hier g c s`. Its excess is then the hierarchy itself, which is monotone. This is the draft's "operator values are additively principal above their argument". One caveat: the start operator `action 0` (`y + ω^y`) is *not* principal at epsilon numbers. Regularity (monotone excess) is the invariant that survives, not principality.

Closure results:
- `reg_iSup`: pointwise suprema preserve `Reg`.
- `it_reg` and `it_var_reg`: iteration preserves `Reg`, also with a monotone point-dependent count.
- `Delta_reg`, `cp_reg`, `deepStem_reg`.
- `pStem_reg`: requires a monotone increment and count.
- `reg_action`; `omop_reg` (the pair's operator).

**Invariant for `ev` (`inv`).** It holds for all terms and all frame stacks:

| zone | invariant | name |
|---|---|---|
| plain | the value is monotone in the base, dominates it, and has monotone excess | `PInv` |
| forest | the operator is regular | `FInv` |
| body | the count is monotone in the point; the stem raises and preserves `Good` and `Reg` | `BInv` |

All of these are monotone in the frame values (`FLe`, pointwise on stacks of equal length). For stems this means `TLe` from every threshold.

The step that needs the excess is the unit:

`op(y) − b = (y − b) + (op y − y)`, with `y = val_b i`.

From this, `incr_monotone`: the increment `val_s k − s` of every copy head is monotone in the point.

## 2. The limit relation (`DeepRequestsLimit`, PROVED)

`LimLe` is proved by induction on `Lim`.

**Congruence rules.**
- `node`, `req`: the outer maps are normal: `a + ω^x`, `Hier g (ω^x) s` (`hier_normal`), and `it S (ω^(a+ω^x)) g s`. So `x ≤ sup` pushes through (`push`).
- `unit`: the forest relation is read at the point `val_b i`.
- `mark`: the body relation is applied to the operator of the left forest, which is regular by `inv`.
- `deep`: left-cancellation (`sub_push`), then `deepStem_push`. The latter says `deepStem` in its first argument satisfies `a ≤ sup aₘ ⟹ deepStem a ≤ sup deepStem aₘ` (successor: attained; limit: `deepStem_limit`).

**Leaf rules.**
- `nodeLeaf`/`reqLeaf` in plain zones and in bodies, and `unitLeaf`: exact. The body count is read pointwise (`body_leaf`), and the unit gives `Hier op 1 = sup op^n` (`iter_facts`).
- `nodeLeaf`/`reqLeaf` in forests (`hier_rep`) and `markLeaf` (`it_rep`): the children nest hierarchies or iterations whose inner index is read at larger points. The index is monotone in the point (from `inv`). So the n-th child dominates, from the threshold `s`, the constant-index iterate `Hier g (ω^{V s}·n)` (respectively `it S (ω^{V s}·n) g`), whose supremum is the parent. The argument uses `Hier_le_from` / `it_le_same` and `Hier_add` / `iter_add`.
- `copyLeaf`: `ev_copyLeaf_ge` (A-R1002). Its hypotheses (regular base stem, increment and count monotone above the point) are now discharged by `inv`.

## 3. What this settles, and what it does not

- **Settled.** The A-R1002 reduction is closed: `gain 2 ≥ ω^ω^(deepStem S Δ 0 OM 0) > L(1)` with no hypothesis. Compared with A-R982–A-R985 (`L(1) < gain 2`), the new lower bound is the A-R994 formula itself.
- **Not settled: exactness.** `ev` undershoots strictly at `t0` (item 4), so A-R994's formula is a lower-bound valuation, not the rank. Whether `gain 2 = ev blockRoot` needs an upper bound: a sup-lawful valuation on a class containing `blockRoot` (`Block.le_of_supLawful`). `ev` is not one (`ev_not_supLawful`). Gemini's claim 2 (`gain 2 > ev blockRoot` along a descent with an inner `unit I₁ (mark kf (copy nil (req 0 (unit nil nil) nil)))`) is now meaningful unconditionally. It would follow from `ev_le_rank` applied to that descendant, together with a strict overshoot that survives the ancestors' limits. **CONJECTURE**, unchecked.
- `lit S OM 0 = supE S OM 0` (calibration of `OM`) is untouched.

## 4. Files

`lean/LogicUnity/CrossRepo/`:

| file | contents |
|---|---|
| `DeepRequestsLimitReg.lean` | `Reg`, `TReg`; hierarchies principal from index 1; stems preserve `Reg`; `omop` |
| `DeepRequestsLimitInv.lean` | `FLe`, `PInv`/`FInv`/`BInv`, `inv`, `incr_monotone` |
| `DeepRequestsLimit.lean` | `push`, `deepStem_push`, `hier_rep`, `it_rep`, `LimLe`, `lim_le`, `ev_lim_le`, `ev_subLawful`, `ev_le_rank`, `gain_two_ge`, `long_lt_gain_two`, `t0_ev_lt_rank` |
