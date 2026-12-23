# The sequences x[n] at epsilon numbers

Seven new modules `RoadCrossRootWqo{Ecall,Ecut,Edesc,Eterm,Ename,Ewide,Eex}`; nothing else was changed. `N = 2^(n+1)`. `C` is the seed (`coreBound`). `tw k x`: `k` powers of ω over `x`.
"Call n has the rank x" is `Call` / `CallAt`: after copy steps the tape is a limit tape whose call `n` has the rank `x`; `CallAt.seq`: then this is entry `n` of the sequence of the tape.

## The canonical tapes [Lean]

These are the tapes of `OrdZ`, written from a term. Outside the chain cones their calls need not agree with `fs`; the last section below compares them.
- **ε-jump** (`eps_calls`, `eps0_calls`): over a block of rank `ε_a`, call `n` is `tw (N+1) (ε_a·2)`; for `ε₀` it is `tw (N+1) 1`.
- **`idx_succ`, `idx_new`, `idx_zero`**: `ε_(a+1)[n] = tw (N+1) (ε_a·2)`; `ε_x[n] = ε_(x[n])` for the other nonzero `x`, where the last digit of `x` changes: `ω^(o+c+1)` becomes `ω^(o+c)·N`; `ω^(o+e)`, `e < ε₀` a limit, becomes `ω^(o+e[N-1])`
  (`e[·]`: mathlib's `fundamentalSequence`, no other shift); a digit that is a point `w` becomes `w[n]`.
- **`seqE_call`**: points. `S_i(p,q,0)[n] = S_i(p,q[n],0)`; `S_i(p,q,s+1)[n] = S_i(p, q[n], S_i(p,q,s)+1)`; `S_i(p,q,x)[n] = S_i(p,q,x[n])` for limits. No normal form is assumed.
- **General letter law** (`Later.letter`, `First.letter`): any block as a letter after a jump that `Advances`.

## The program [Lean]

`seqE` (points), `seqD` (descriptions), `seqZ` (all terms `Te Ix` of `OrdZ`): each returns an optional term.
- **`seqD_call`, `seqZ_call`**: an answer `s` means that call `n` of the canonical tape has the rank `s.val`, for every `n`.
- **`seqD_none`, `seqZ_none`**: no answer exactly for 0, for successors, and if the path of last letters ends at `C` (`Desc.toSeed`, `Stops`): `C`, `ε_(C·2)`, `S_i(p,C,0)`, `C·ω^C`, …
- **`seqD_nt`, `seqZ_nt`**: each answer has a normal term. **`call_in`**: that term has a tape exactly if the rank is one of `OrdW`.

## The sequence `fs` (every limit tape in a chain cone, by `fs_any`) [Lean]

- **`fs_eps0`**: `ε₀[n] = tw (N+1) 1`.
- **`Frame.lim`, `Frame.succ`**: if a chain cone holds the tape of a base of rank `ε_α` with letters below a block of rank `b`, and a chain cone holds this block itself (`Frame.low`): `ε_(α+x)[n] = ε_(α+x[n])` for limits `x < b`, and `ε_(α+x+1)[n] = tw (N+1) (ε_(α+x)·2)` for `x+1 < b`.
- **`fs_eps_low`, `fs_eps_low_succ`**: `ε_x[n] = ε_(x[n])` for limits `x < ω^ω`; the tower for `ε_(x+1)`, `x < ω^ω`.
- **`fs_eps_ww`**: `ε_(ω^ω)[n] = ε_(ω^(N-1))`, while `(ω^ω)[n] = ω^N`. So `ε_(λ[n])` is false at `λ = ω^ω`, and right at all smaller limits.
- **`fs_eps_up`, `fs_eps_up_top`, `fs_eps_up_succ`**: above one of the fixed points `z_m = zr m`, `m` a natural number (`z_0 = C`; not all fixed points of ε are of this form), with `i_0 = z_m`, `i_(k+1) = i_k+ε_(i_k)`: `ε_(i_k+x)[n] = ε_(i_k+x[n])` for limits `x ≤ ε_(i_k)`, and the tower for `ε_(i_k+x+1)`, `x < ε_(i_k)`.
  **`walk_cover`**: every index above `z_m` and below the next fixed point of ε lies in one of these ranges. This next fixed point lies below `z_(m+1)` (`fix_between` in `WqoEgap`).

## Calls outside the class [Lean]

- **`seed_out`**: from some number on (existence, no bound given) the calls of the tape of `C` have ranks between `ε_(ε₀)` and `C`. `gap_core`: there `OrdW` has no rank.
- **`core_om`**: `ε_(C+ω)` is a rank of `OrdP`; its calls `ε_(C+N)` are ranks of `OrdW` and not of `OrdP`.
- **`point_om`**: `S_0(C,C,ω)` is a rank of `OrdP`; its calls `S_0(C,C,N)` are no ranks of `OrdW`. The program gives them as terms.

## Not covered

- `fs` at `ε_λ` for `ω^ω < λ < C`, for `λ` from the next fixed point after `z_m` up to `z_(m+1)`, at the fixed points themselves, and at the points `S_i`. The canonical tapes there are not in a chain cone in the cases tried [computation, `inChain`], so the calls of the canonical tape say nothing about `fs`.
- What the calls of `C` are, beyond the bounds. The first three have 9, 13 and 21 rows and no tape of `OrdW` has their rank [computation].
- Terms with more points than `Expr` has (parts of rank below `C`, uninscribed steps, two cuts).

## Computation

With `tape.sh --calls`, `--sequence`: towers at ε₀, ε₁, ε₂, ε_(ω+1), ε_(C+1); `ε_ω[n] = ε_N`, `ε_(ω²) → ε_(ω·N)`, `ε_(ω^ω) → ε_(ω^N)` on the canonical tape (`fs` has `N-1`), `ε_(C·ω) → ε_(C·N)`, `ε_(C^ω) → ε_(ω^(C·N))`. All agree with the theorems.
The tool did not decide the ranks of the calls at the points `S_1`, `S_2` within 40 s; there only the theorem speaks.
