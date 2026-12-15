# Shared-root indices and finite reach offsets

2026-12-15 · Proof guide for A-R1063. All statements below use
`presents (· ≤ 2) false rows` and positive k.

## RnRootKExact

A predecessor reaching R_k would reach R_k+T_k by transitivity and hence
its own translate by T_k, contradicting minimality. The hard wall W(k,0)
bounds the reach from above. The κ-index law now applies to this root.
Additivity and right cancellation of a finite ordinal give
`valueIndex_W_iff`. For a rooted key with parameter j and rank in the
encoder domain, `encoder_extends_rooted_iff` requires the κ-index of
R_(j+2) to be ε₀^(j+2), independently of the finite tail.

The shift argument in `wall_mul_omega_le_rootMin` uses a two-point
test separated by T_k. It cannot fit below a hard wall H < R_k+T_k.
Shifting down over earlier walls gives H·ω ≤ R_k.

## RnRootKStep

`Tower` packages the least root Y for offset D, the exact endpoint wall,
and a finite type invariant witnessing the minimum. `Tower.step` moves the
interval to (Y+D)·ω and increases D by one. The base uses the shared-root
covering at k pairs. Iteration gives `rk_isLeast` and `rk_isLh` for
r(k,0) = R_k and r(k,n+1) = (r(k,n) + (T_k+n))·ω.

For one pair `rk_one_W` identifies the old A-family recurrence. For k ≥ 2,
T_k+n < T₁·ω ≤ R_k, so multiplication by ω absorbs the finite-step
offset (`rk_eq`). In every case R_k·ω^n ≤ r(k,n). Since T_k+n < T_(k+1),
`rk_le_next` bounds every r(k,n) by the next root. Continuity gives
the factor ω^ω. Computing the next root exactly still requires a matching
construction or a classification of longer reaches.
