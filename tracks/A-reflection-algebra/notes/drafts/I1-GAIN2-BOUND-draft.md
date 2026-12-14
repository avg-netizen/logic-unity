# I1 / Candidate A: one-sided rank theorems, the move law of `ev`, and two separations (continues A-R1000)

2026-12-14 · draft · Claude subagent (Lean) · new files only:
`lean/LogicUnity/CrossRepo/DeepRequestsBound{Rank,Mono,Law,Move,Sep}.lean` and this note.

Grades:
- **PROVED** means kernel-checked, with no `sorry` and no `native_decide`. Every `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
- **CONJECTURE** means a paper argument that has not been checked.

Build: `lake build LogicUnity.CrossRepo.DeepRequestsBoundSep` (4,059 jobs; it pulls in the other four modules). Nothing is added to `LogicUnity.lean`.

## Summary

1. **One-sided rank theorems (PROVED).** `SubLawful P V` gives `V t ≤ rank t`, and `SupLawful P V` gives `rank t ≤ V t`. Each takes the four laws as inequalities on a class `P` that is closed under the steps. Consequences: `V blockRoot ≤ gain 2`, and respectively `gain 2 ≤ V blockRoot`.
2. **Monotonicity (PROVED).** `it`, `cp` and `deepStem` are monotone in the transformer, the operator, the count and the increment, compared from a threshold. Consequences:
   - `chain ≤ pchain`;
   - the copy-leaf law of `ev` holds as an inequality (`≤ sup` of the children) whenever the increment and the count do not drop above the point.
3. **The move law of `ev` holds exactly (PROVED).** It holds for all eleven move rules in every zone, at the actual frame values. Lift invariance of `ev` is also PROVED. At the roots this gives `ev t = ev u`.
4. **Separations (PROVED).** `ev` is not lawful. Two independent root instances each have a literal limit child whose `ev` value strictly exceeds the parent's:
   - `t0`, a copy leaf;
   - `T2`, a marker leaf (Gemini memo claim 1).

   `ev` is also not sup-lawful.
5. **Value of `block` (PROVED).** `ev blockRoot = ω^ω^(deepStem S Δ 0 OM 0)` (A-R994's formula), and `longMinimum 1 < ev blockRoot`.
6. **Lower bound on gain 2.** `gain 2 ≥ ω^ω^(deepStem S Δ 0 OM 0)` is PROVED *conditional only on the limit inequality* `ev t ≤ ⨆ₘ ev (f (m+1))` for scoped root limits `Lim t f`. The empty, leaf and move laws are discharged. The limit inequality itself is a CONJECTURE (§6).
7. **Exactness.** The A-R994 formula is not an exact valuation (item 4). Whether `gain 2` equals `ev blockRoot` is still open; the argument is in §5.

## 1. One-sided rank theorems (`DeepRequestsBoundRank`, PROVED)

`SubLawful P V` has the following fields:
- closure of `P` under moves, limit children and leaf predecessors;
- `V nil = 0`;
- `V (node i nil) ≤ V i + 1`;
- moves do not decrease `V`;
- `V t ≤ ⨆ₘ V (f (m+1))` along `Lim t f`.

Consequences:
- `Term.rank_ge`: `HasRankRaw t.rows α → V t ≤ α`.
- `Block.ge_of_subLawful`: `V blockRoot ≤ gain 2`.
- `SupLawful` is the dual. `Term.rank_le` and `Block.le_of_supLawful` follow from it.
- `Lawful.subLawful`: every lawful valuation is sub-lawful.
- `rank_moves`: ranks propagate forward along M calls.

**Why the proof is by induction on the rank derivation and not on `V`.** A-R997's `rank_append` inducts on `V`. That fails here, because a sub-lawful valuation may give a limit child a value above its parent. Section 4 shows that `ev` really does this.

## 2. Monotonicity (`DeepRequestsBoundMono`, `DeepRequestsBoundLaw`, PROVED)

Definitions:
- `Good g` means `g` is monotone and expansive.
- `LeFrom σ g h` means `g x ≤ h x` for all `x ≥ σ`.
- `TLe σ T T'` means: whenever `g` is good, `h` is expansive and `LeFrom σ g h`, then `LeFrom σ (T g) (T' h)`.

Only the smaller operator needs to be monotone. This matters because a `pStem` with a non-monotone increment need not preserve monotonicity.

Results:
- `Hier_le_from`, `Delta_le`, `it_le` and `cp_le` are the comparison lemmas.
- `deepStem_le` is monotone in the increment, the base transformer, the count and the operator.
- `deepStem_good`: copy-head stems over a good base send good operators to good operators, so they are monotone in the point.
- `chain_le_pchain`: if `a ≤ A x` and `v ≤ V x` for all `x ≥ σ`, then `chain a S v n ≤ pchain A S V n` from `σ` on. This is A-R1000's step 1.
- `copyLeaf_ge`: `deepStem (A s + 1) S (V s) g s ≤ ⨆ₘ pchain A S V (2^(m+1)−1) g s`. Its hypotheses are that `A` and `V` do not drop above `s`.
- `ev_copyLeaf_ge`: the same statement for `ev`, with `incr k ρ` and `(ev b ρ).val`.
- `pStem_good`, `pchain_regular`: regularity (`TGood`, `TRefl`) is preserved when `A` and `V` are monotone.
- `ev_nil`, `ev_leaf` (exact).

## 3. The move law of `ev` (`DeepRequestsBoundMove`, PROVED)

**Lift invariance.**
- `FRel c δ ρ ρ'` relates two frame stacks: the lengths differ by `δ`, levels below `c` read the same, and level `r ≥ c` of `ρ` is level `r+δ` of `ρ'`.
- `FRel.push` shows the relation survives pushing a common frame.
- `ev_lift`: `ev (t.lift c δ) ρ' = ev t ρ` for **every** term. No scoping hypothesis is needed, because levels beyond the stack read the default `0` on both sides.

**Actual frames.**
- `Cons fs ρ`: `ρ[r]` is the value of `fs[r].list` read on `ρ.take r` at its owner's base. The base `fbase` is `0` for a node owner and `look ρ c` for an owner in request form `c`. Owner forms point outward.
- `mat_val`: the lifted material of frame `c`, read at its owner's base, is `look ρ c`.
- `Cons.push`: entering a unit pushes its actual value.

**`Move.ev_agree`.** It needs `t.Ok A fs.length`, the scope bound, `FormLt own` and "no frames at the roots/kids zones". Under these, every move preserves:
- for plain zones, `val` at `fbase own ρ`;
- for forests, `op` at the point `s` with `Cons fs (ρ++[s])`;
- for bodies, `act g s` for all `g`.

The five non-trivial rules reduce as follows:

| rule | identity |
|---|---|
| `unit0` | `y + ω^y` |
| `mark0` | `Delta g s = Hier g (ω^s) s` |
| `copy` | `deepStem 0 = cp`, with `s − s = 0` |
| `om`, `kf` | `(y + ω^y) − y = ω^y` |
| `reqLeaf` | `mat_val` |

The congruence rules (`node`, `req`, `unit`, `mark`, `deep`) need agreement only at the actual point. That suffices because no move enters the base of a copy head, or the left forest of a marker or forest node.

`ev_move_root`: `Move [] none t u → t.Ok Top 0 → ev t = ev u`.

## 4. Separations (`DeepRequestsBoundSep`, PROVED)

**Copy leaf.** Let `t0 = node nil (node nil (unit nil (mark kf (copy nil (node (unit nil nil) nil)))))`. Its literal children are `kid m` (`Lim.copyLeaf`).
- `incr (unit nil nil) [] = ω^·` (`incr_unit`).
- `ev t0 = ω^ω^(deepStem 2 Δ 0 OM' 0)`, where `OM' = kfop`, which equals `OM` (`kfop_eq`).
- `ev (kid m) = ω^ω^(pchain (ω^·) Δ 0 (2^m−1) OM' 0)`.

`sep_body`: for every good `g`, `deepStem 2 Δ 0 g 0 < pchain (ω^·) Δ 0 1 g 0`. The proof:
1. The child applies `X = pStem (ω^·) Δ 0` twice.
2. `X h 0` applies `Δ`, which applies `h` twice.
3. So the child is at least `X g (X g 0)`.
4. At the inner point `t = X g 0 > 0`, the increment is `ω^t > 2`.
5. `deepStem 2 Δ 0 g` is monotone in the point.

Consequences:
- `kid_one_gt`: `ev t0 < ev (kid 1)`.
- `ev_not_lawful`: `¬ Lawful (ev · [] |>.val 0)`.
- `t0_sub`: at `t0`, the sub-limit inequality holds strictly.
- `ev_not_supLawful`: `ev` is not sup-lawful.
- `t0_rank_gt`: if `ev` is sub-lawful on a class containing `t0`, then `ev t0 < rank t0`. The formula is then not the rank at `t0`.

**Marker leaf (Gemini memo claim 1).** The memo's term `node nil (unit …)` does not type, because `unit` lives in the items zone. With a second root node it is `T2 = node nil (node nil (unit (node nil nil) (mark nil (node (req 0 nil nil) nil))))`.
- `T2_val`: `ev T2 = ω^ω^(it Δ (ω^(ω+1)) (action 0) 1)`. This is the memo's value.
- `kid2_val`: `ev (kid2 1) = ω^ω^(it Δ (ω^ω) h 1)` with `h t = it Δ (ω^ω^t) (action 0) t`.
- `sep_mark` and `T2_kid_gt` give the strict separation, and `ev_not_lawful'` follows.

So claim 1 holds as stated, up to the typing fix.

## 5. The value of `block`, and the exactness question

PROVED:
- `incr_K' = S`. The chain is `deepStem 1 Δ 0 (action 0) 0 = supE ω (action 0) 0 = supB (action 0) 0 = S`.
- `ev_blockRoot`: `ev blockRoot = ω^ω^(deepStem S Δ 0 OM 0)`.
- `Delta_OM_zero`: `Δ OM 0 = longMinimum 1`.
- `long_lt_ev_blockRoot`: `L(1) < ev blockRoot`.
- `formula_lit`: `deepStem S Δ 0 OM 0 = lit S OM 0`. This is memo claim 3, first step. The step to `supE S OM 0` needs a calibration of `OM` (`lit_E` wants `Calibrates f OM`) and was not attempted.
- `gain_two_ge_of_lim`: the limit inequality implies `gain 2 ≥ ω^ω^(deepStem S Δ 0 OM 0) > L(1)`.

**Exactness.**
- As a *valuation*, the A-R994 formula is refuted (§4). `Block.gain_two` cannot be instantiated with `ev`.
- For `block` itself the question is not settled. `block`'s own limit (`copyLeaf nil nil`) has constant increment 0, and there the law holds exactly (`copyLeaf_law_const`).
- A strict gap `gain 2 > ev blockRoot` needs an overshoot that survives every ancestor's limit. Memo claim 2 proposes such a descent: `child 0 ⇝ … unit I₁ (mark kf (copy nil (req 0 (unit nil nil) nil)))` with `val I₁ > S`. I did not check the descent. Even granted, it yields only `rank > ev` *through* the sub-lawful lower bound, so it inherits the conjecture of §6. **CONJECTURE.**

## 6. What remains for the unconditional lower bound

Only `Lawful.lim` in "≤ sup" form, for `ev` on scoped root limits, is left.

Plan:
1. Define a zone relation `LimLe`, analogous to AstraA3's `Converges`, that holds for all frames and bases.
2. Push it through the congruence rules. The outer maps are normal, or are a sup at limit arguments; `deepStem` is continuous in the increment by `deepStem_limit`.
3. Discharge the leaf rules:
   - `nodeLeaf`, `reqLeaf`, `unitLeaf` are exact;
   - `copyLeaf` is `ev_copyLeaf_ge`;
   - `markLeaf` is the analogue of `copyLeaf` with the count.

Step 3 needs a global regularity invariant for `ev`:
- forest operators are monotone and `op y − y` is monotone;
- body stems satisfy `TGood ∧ TRefl`;
- list values are monotone in the base and in the frame values.

The likely key lemma is that operator values are additively principal above their argument, which gives `op y − y = op y`.

## 7. Files

`lean/LogicUnity/CrossRepo/`:

| file | lines |
|---|---|
| `DeepRequestsBoundRank.lean` | 409 |
| `DeepRequestsBoundMono.lean` | 241 |
| `DeepRequestsBoundLaw.lean` | 82 |
| `DeepRequestsBoundMove.lean` | 404 |
| `DeepRequestsBoundSep.lean` | 390 |

No existing file was edited.
