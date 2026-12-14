# I1 gain 2: calibration of the A-R1005 bound, and strictness reduced to index-0 children (draft)

2026-12-14 · Claude subagent (Lean). Continues A-R1002/A-R1005; checks the two Gemini memos
of 2026-12-14 (`processed/2026-12-14-i1-a-r994-gain2-referee-and-calibration.md`,
`processed/2026-12-14-i1-a-r997-refutation-of-pointwise-val-and-gain2-floor.md`).
New files only: `lean/LogicUnity/CrossRepo/Gain2Calibration{,Strict,Chain}.lean` (built here
with `lake build` of the three modules; no `sorry`, no `native_decide`; every printed axiom
list is `propext, Classical.choice, Quot.sound`), probe
`tracks/A-reflection-algebra/code/i1_gain2_descent_probe.py`.

## 1. Calibration (target 1): PROVED, the memo's closed form is correct

`F₀ := enumOrd C`, where `C = {z | DeepForestPointer.Closed z}`: the epsilon numbers fixed by
every depth `D δ (scale 0)` with `δ < z`.

| Lean (`Gain2Calibration`) | statement |
|---|---|
| `C_sSup`, `C_unbounded`, `F0_normal` | C is closed and unbounded, so F₀ is normal |
| `nextRange_F0` | `Hier OM 1` is the next-range function of F₀ (from `closed_next`) |
| `delta_form` | for x ≥ 1, `Delta OM x = F₀(b + ω^ω^x)` where `F₀ b = Hier OM 1 x` |
| **`calibrates_F0`** | `Calibrates F₀ (Delta OM)` |
| `F0_zero` | `F₀ 0 = longMinimum 1` |
| `OM_zero`, `S_eps` | `OM 0 = S` (small Veblen ordinal); `ω^S = S` |
| **`lit_S_eq_supE`** | `lit S OM 0 = supE S OM 0` |
| **`deepStem_S_eq`** | `deepStem S Δ 0 OM 0 = D S F₀ 0` |
| `D_S_least` | `D S F₀ 0` is the least z > 0 with `D i F₀ z = z` for all i < S |
| **`bound_eq`** | `ω^ω^(deepStem S Δ 0 OM 0) = D S F₀ 0` |
| `long_lt_D_S`, `D_S_lt_closed1` | `L(1) = F₀ 0 < D S F₀ 0 < z` for every z of the next closed type (`Closed1 z`: ω^z = z and `D δ F₀ z = z` for all δ < z), i.e. below F₁(0) |
| `Gain2CalibrationStrict.gain_two_ge_D` | **A-R1005 in closed form: `D_S(F₀)(0) ≤ gain 2`** |

How: `nextFixed` comes from `Relative.lfp_of_bounds` with two bounds: `F₀ x ≤ Delta OM x`
(by `delta_form`, since x ≤ ω^ω^x), and `Delta OM x < θ` below every fixed point θ of F₀ (θ is an
epsilon limit of closed points, so `Hier OM 1 x < θ`, then additive principality). The memo's
one sketchy line ("ι(t) ≥ t") is not needed. Every other step is the memo's chain
(`deepStem_lit`, `lit_delta`, `lit_E`, `supE_least_common`, `range_limit`).

**Where it sits.** L(1) = F₀(0) < D_S(F₀)(0) < F₁(0): the small-Veblen construction (depths
below S) rebuilt over the enumerator of the L(1)-type points, strictly below the first point
of the next closed type. PROVED.

**BHO (coordinator's question).** In Lean: L(1) < towerMinimum 2 < howardThreshold
(`longMinimum_bounds`), and `howardThreshold` is identified with the Bachmann–Howard ordinal
only through Wilken's Corollary 4.17 (A-R239, external). The comparison of D_S(F₀)(0) with
towerMinimum 2 or howardThreshold is **not** in Lean: the rows side only describes reaches up to
x^x (`power_iff`, `self_power_iff`). CONJECTURE, on the standard reading (G4's, not Lean) that
D_δ(scale 0)(0) ≈ ψ(Ω^Ω^(1+δ)) and L(1) = LVO = ψ(Ω^Ω^Ω): F₀ enumerates LVO-type points,
D_S(F₀)(0) ≈ ψ(Ω^(Ω^Ω + Ω^S)), and F₁(0) ≈ ψ(Ω^(Ω^Ω·2)). All of these are far below
BHO = ψ(ε_{Ω+1}); even the whole tower of closed types F_k stays below roughly ψ(Ω^Ω^(Ω+1)).
So **the proved bound is below BHO (CONJECTURE, robust under that reading)**. Nothing here
bounds gain 2 from above. The overshoot of §2 (a copy-head depth that grows with the point)
is the step that leads from fixed depths to the next closed type. At best it suggests gain 2
reaches about F₁(0) (CONJECTURE), which is still below BHO on the same reading. There is no
evidence here that gain 2 reaches BHO, and none against Qi's ψ(Ω_ω) beyond the absence of a
mechanism.

## 2. Strictness (target 2): reduced in Lean to two index-0 limit children

**Gemini's descent, checked.** Steps 1–5 of the A-R997 memo are correct in the grammar. Lean
(`Gain2CalibrationChain`, `c0 … c13`, each step a kernel-checked `Term.Move [] none` or
`Term.Lim`) goes from `c0 = blockRoot` to
`c13 = wrap (copy (copy nil k') k')`, where `k' = req 0 (unit nil nil) nil`, in 13 root steps.
Memo steps 6–7 (D₀, I₁) are unnecessary: `c13` already overshoots.

**Overshoot: PROVED.** `ev_nested_gt`: for every k with `y ≤ incr k [] y` for all y,
`ev(wrap (copy (copy nil k) k)) > ev(blockRoot) = D S F₀ 0`. The value applies
`X g s = deepStem (incr k [] s) Δ 0 g s` twice. The second application is at
y = X OM 0 > OM 0 = S, where the increment is at least y > S. `incr_req` covers `k = req 0 i j`.
So `c13_gt : D S F₀ 0 < ev c13`.

**Rank transfer: PROVED for moves and children f(m+1).** `rank_move`, `rank_lim`, `rank_desc`,
`ev_desc_le`: every descendant of `block` through root moves and limit children of index ≥ 1
has ev ≤ gain 2. `gain_two_gt_of_desc`: such a descendant of the form `wrap (copy (copy nil k) k)`
with an increment at least the point gives **gain 2 > D_S(F₀)(0)**.

**The gap, exactly.** Two of the 13 steps are limit children of index 0: `block → child 0` (c0→c1)
and the marker leaf c3→c4 (`m = 0`). `HasRankRaw.lim` ranges only over `E(p, m+1)`, and
`E(p,0) = p.dropLast` is never ranked by the derivation. So the memo's step
"gain 2 > rank(child 0)" has no support in the rank relation as defined. Lean:
`gain_two_gt_of_index0 (h0) (h3) : D S F₀ 0 < gain 2`, where h0 and h3 say that the
index-0 child at those two places has a rank no larger than its parent's.
`gain_two_gt_of_index0_all` takes the general version instead.

**No index-0-free descendant was found.** EXECUTED, bounded probe (`i1_gain2_descent_probe.py`):
* every choice of the first ≤ 8 limit indices in {0,1} (then 1) that reaches a nested head
  with a `req` list uses ≥ 2 index-0 children (shortest: (0,0,1,1,1), 13 steps; also
  (1,0,0,1,1,1), where block's own child has index 1);
* index 1 everywhere: after 18,200 steps the term has 1.3·10⁸ nodes and the top list K never
  reached `node k nil`.

Why: inside K every request reads frame 0, so `ev` is exact there and nothing overshoots. A
nested head needs K to resolve to `node k nil`, a descent from about `lit 2 (action 0) 0`
whose index-1 path is out of reach.

**Verdict.** Strictness is PROVED conditional on h0 and h3, and is a CONJECTURE unconditionally.
The missing law is "rank(E(p,0)) ≤ rank(p) for limit p" (E(p,0) = dropLast p, a prefix of
E(p,1)). Two routes would close it: a prefix-monotonicity lemma for raw ranks (the stable-prefix
machinery `rank_ge_append` gives it only for root-level continuations), or a sub-lawful
valuation that sees the overshoot.

## Status

* PROVED: calibration (§1); the overshoot; the 13-step chain; strictness under h0 and h3.
* EXECUTED: the descent probe.
* CONJECTURE: gain 2 > D_S(F₀)(0) unconditionally; the bound and gain-2 heuristics are below BHO.
