# The sequences at ε_x for ω^ω ≤ x < ζ_0, and up to ζ_2 except at the fixed points

Five new modules `RoadCrossRootWqo{Fseg,Fwalk,Fzeta,Fprog,Fex}`; nothing else was changed. `N = 2^(n+1)`. `x[n]` is `fs`. `tw k x`: `k` powers of ω over `x`.
`ζ_i` (`zet i`): the fixed points of `a ↦ ε_a` in order. `t_j`: `ε₀, ε_(ε₀), …` (`Compose.tower (j+1)`).

**Correction to the claim and the task**: `C` is a fixed point of ε, but not the first one. `zet_core`: `ζ_2 < C`. The law for all `x` is proved below `ζ_0`, and with other bases between `ζ_0` and `ζ_2`. Between `ζ_2` and `C` it is open.

## The law below ζ_0 [Lean]

- **`fs_eps_succ`**: `ε_(y+1)[n] = tw (N+1) (ε_y·2)`, for `y+1 < ζ_0`.
- **`eps_rule_iff`**: let `x < ζ_0` be a limit with the last term `ω^e` (`x = c+ω^e`, `ω^e` divides `c`, `e ≠ 0`). For every `n`: `ε_x[n] = ε_(x[n])` if and only if `e ≠ ω` and `x` is none of the `t_j·ω`.
- **`fs_eps_drop`**: `ε_(c+ω^ω)[n] = ε_(c+ω^(N-1))`, while `(c+ω^ω)[n] = c+ω^N`. One power less, at every `x` with the last term `ω^ω`.
- **`fs_eps_jump`**: `ε_(t_j·ω)[n] = ε_(t_j·(N+1))`, while `(t_j·ω)[n] = t_j·N`. One copy more.

So the guess "the rule fails exactly where the chain tape copies one block less" is false: at `ε₀·ω` it copies one block more (`ex_jump`).

## Reason for the two exceptions [Lean]

Below `ζ_0` the chain tapes write the ε-step with one row (`seg`), so a letter of rank `ω^(1+e)` gives `ω^e` in the index (`letter_seg`). The calls of the letter are divided by ω on the left: this changes the result for `e = ω` only (`quot_keep`, `quot_drop`).
Above `C`, on the tapes `Frame` uses, the step has two rows and a letter `ω^e` gives `ω^e`: no shift at `ω^ω` there (`fs_eps_up`).
The tape for `t_j·ω` stands over a base whose index is already `t_j`; before the call this summand is absorbed, after the call it is not.

`Frame` did not apply below `C`. `SegFrame` takes its place.

## General form [Lean]

`FreeBase Z z` (hypothesis): `Z` is a block of rank `ε_z`, not empty, and chain cones hold the tapes `freeB Z k` for all `k`. With `z = 0` or `ε_z = z`, and no fixed point of ε in `(z,x]`: `FreeBase.succ`, `FreeBase.keep`, `FreeBase.drop`, `FreeBase.jump`.
With `i_0 = z`, `i_(k+1) = i_k+ε_(i_k)` the second exception is `x = ε_(i_j)·ω`, with the call `ε_(i_(j+1)+ε_(i_j)·N)`. For a fixed point `z` and `j = 0`: `ε_(z·ω)[n] = ε_(z·(N+2))`.
Bases: `free_zero` (`rootZero`, `z = 0`), `free_one` (`baseOne`, four rows, `ζ_0`), `free_two` (`baseTwo`, `ζ_1`). `FreeBase.close`: the closing row has the next fixed point as its rank.

## The program [Lean for its correctness, computation for its runs]

`shiftIx w n` takes a name `w` and returns a name. **`shiftIx_ord`**: if `w < zetN` (a comparison of names), `w` is a limit and `u` is a name of `ε_w`, then `ε_w[n] = ε_(shiftIx w n)`.
It gives the index. A program from `w` to a name of `ε_w` is not included; `u` is a hypothesis.

Runs with `#eval` (`scratch/A6.lean`, `scratch/A10.lean`; about 10 to 30 s each, the kernel does not reduce it): `ω^ω·2 ↦ ω^ω+ω, ω^ω+ω^3`; `ω^ω ↦ ω` (while `(ω^ω)[0] = ω^2`); `ε₀ ↦ ε₀[0]`; `ε₀·ω ↦ ε₀·3`. All as the theorem says.
The further runs in `scratch/A7.lean` (14 min) and `scratch/A11.lean` (6 min; among them call 1 at `ε₀·ω`, and `ε₀·ω+ω^ω`, `ε₀·ω^2`) were stopped before they gave output. For these only the theorem and the tape computation below speak.

## Chain tapes and calls [computation]

`scratch/A4.lean`, `scratch/A5.lean`; ranks compared by names, for `n = 0, 1`. All agree with the theorems. `r` stands for the rows `(0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,4,5,6,7)/2` of ε₀ after the stem.

| x | rows after r | index of call n |
|---|---|---|
| ω^ω | (3,4,7,8)/1 (0,1,2,7,8,9)/3 (7,8,9,10)/1 | ω^(N-1) |
| ω^ω·2 | those, (3,4,10,11)/1 (0,1,2,10,11,12)/3 (10,11,12,13)/1 | ω^ω+ω^(N-1) |
| ω^(ω^2) | those of ω^ω, (0,1,2,8,10,11)/3 | ω^(ω·N) |
| ω^(ω^ω) | those of ω^ω, (7,8,10,11)/1 | ω^(ω^(N+1)) |
| ε₀ | (3,4,7,8)/1 (3,4,7,8,9)/2 | ε₀[n] |
| ε₀+1 | those of ε₀, (3,4,9,10)/1 (0,1,2,9,10,11)/3 | successor: tower |
| ε₀+ω | those of ε₀+1, (0,1,2,9,11,12)/3 | ε₀+N |
| ε₀+ω^ω | those of ε₀+1, (0,1,2,10,11,12)/3 | ε₀+ω^(N-1) |
| ε₀·ω | those of ε₀+1, (9,10,11,12)/1 (9,10,11,12,13)/2 (0,1,2,9,13,14)/3 | ε₀·(N+1) |

Also run: ω^2, ω^ω+ω, ω^(ω+1), ω^(ω+1)+ω^ω, ω^(ω·2), ω^(ω^(ω+1)), ε₀·ω+ω^ω, ε₀·ω^2, ε_(ε₀)·ω, ζ_0+ω, ζ_0+ω^ω, ζ_0·ω.
These are the tapes the proofs use. Other chain tapes of the same rank have the same sequence (`fs_any`).
At `x = ω^(ω^ω)` the rule holds: `x[n]` itself is `ω^(ω^(N+1))` there, not `ω^(ω^N)`.

## Not covered

- `x` between `ζ_2` and `C`: the law holds above each fixed point with a `FreeBase`, but only the three bases above are proved. That such a base exists for every fixed point below `C` is open; it is not claimed.
- `x` above `C` from the next fixed point after `z_m` up to `z_(m+1)` (`fix_between`: this range is not empty).
- The ranks `ε_x = x` at fixed points themselves, except `ζ_0`, `ζ_1`, `ζ_2`: `fs_fixed_three` in `RoadCrossRootWqoOpen` (added by the open-points audit). There is no `FreeBase` at `C` (`no_base_core`).
- `shiftIx` is for `x < ζ_0`.
