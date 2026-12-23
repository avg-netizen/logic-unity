# Runs with k+1 copies at every rank

Two new modules `RoadCrossRootBases{Copy,CopyList}`; no existing module was changed. `F_u` is `fast u`, `H_u` is `hardy u`, `u[k]` is `fs u k`; names `u` are the ordinals below the height of the chain cones. `Cn P u`: the tape `P` is reached from some `family epsStep m` and has the rank named `u`.

One counter `k` for finitely many tapes; a tape at rule 1 is taken away and the counter goes up by 1.
- **Convention A** (`PlayH`, tapes `HydT`): rule 3 puts back `k+1` copies and raises the counter; rule 4 puts back one tape, and the counter stays.
- **Convention B** (`PlayA`, tapes `HydB`): rules 3 and 4 both put back `k+1` copies and raise the counter.

## 1. The greatest final counter [Lean]

- **`copy_list`, `all_list`**: for finitely many names, any, no strategy ends later than the one that always works on the smallest name: finish the names in increasing order. The value is `chainV hyd l k` (A) and `chainV hydA l k` (B), `l` the increasing list: the values for the single names, one after the other.
- **`copy_greatest`, `all_greatest`**: for one name `u` it is `hyd u k` and `hydA u k`. So the natural guess `hyd` is right at every rank; there is no counterexample.
- **`tapes_greatest`, `tape_greatest`**: the same on tapes of the chain cones, for lists and for one tape.

Waiting with a limit tape until the counter is large is part of this strategy: a limit name waits until all smaller names are finished. It gains nothing beyond that.

- **`order_only`**: if the names are finished one after the other, only the increasing order gives the greatest value, for every `k` and both conventions. `order_strict`, `orderA_strict`: for `a < b`, `b` first is strictly worse than `a` first.

## 2. Against F [Lean]

- **`copy_fast`, `all_fast`**: `F_u(k) ≤ hyd u k ≤ hydA u k < F_u(k+1)`, for every name `u` and every `k`. The index moves by less than 1, under both conventions.
- `hydA_limit`: for a limit `u`, `hydA u k = hydA (u[k]+1) k`, between `F_(u[k]+1)(k)` and `F_(u[k]+1)(k+1)`. The copies at a limit are worth one successor at `u[k]`.
- `chain_fast`, `chainA_fast`: for lists the greatest value is at least the values of `F` one after the other from `k`, and below those from `k+1`.

## 3. Against H at the natural sum [Lean]

For names `u < ε₀` and names `p` of `ω^u` (`PowsL`); `s` is the natural sum of the `ω^u`.
- **`copy_hardy`**: under A every play ends at most at `H_s(k)`, at the same counter; under B before `H_s(k+1)`.
- `hyd_le_hardy`: `hyd u k ≤ H_(ω^u)(k)`.
- **Under B the same counter is not enough** (`omega_zero`): at rank ω and `k = 0` the greatest value is 14, and `H_(ω^ω)(0) = 10`. Under A it is 4.

From ε₀ on nothing is said here about `H`; the bounds by `F` hold there too.

## 4. Values [Lean]

- `copies_omega`: at rank ω the greatest value is `hydN (2^(k+1)) k` (A) and `hydN (2^(k+1)+1) k` (B), `hydN` the recursion for finite ranks.
- `order_ex`: ranks 1 and ω, `k = 0`: ω first ends at 10, rank 1 first at `hydN 8 2`, which is larger.

## 5. Proof

`GoodV` collects what is used of the values `f u k`: strictly increasing in `k`, above `k`, monotone along the descent with index `k`, and **`rows`: the final counter of a name bounds its number of rows**. The last point makes the comparison of different infinite ranks possible: a larger name gives a larger value only if the counter is large enough for the smaller name, and after the smaller name is finished it is.
- Copies (`copy_step`): let `K` be the counter after the smaller names `l`. The new list has `k+1+|l|` names, at most `K+1`, all passed by the descent from the name `w` that is copied at `K`. So it ends at most where `K+1` times `w` ends from `K+1`.
- One tape at a limit (`lim_step`, `shift`): `v[k]` is put before the names `t_1 ≤ … ≤ t_r` between `v[k]` and `v`. Replace `v[k], t_1, …, t_r` by `t_1, …, t_r, v`, each by the next.
- `down_gap`: `u[n]+1` lies on the descent from `u[n+1]` with index `n+1`; this gives the upper bound by `F` under B.

## 6. Check by computation

`scratch/brute.py`: all plays against the formula, one to three names out of `0, 1, 2, ω, ω+1, ω·2, ω²`, `k ≤ 2`, both conventions, counters up to 60 [computation].
- With the true sequences 70 cases stay under the cap and agree; only two of them have an infinite rank (ω at `k = 0`, A and B).
- With the slower sequence `ω[n] = n+1` 75 cases agree, 7 with an infinite rank. This is a test of the strategy only; the theorems are for the true sequences.
- 644 and 639 cases go over the cap, so at infinite ranks the evidence is the proof, not the computation.

## 7. Not covered

- The **least** final counter with copies. By computation at rank ω, `k = 0`, B: 11, against the greatest value 14.
- Other numbers of copies than `k+1`. The proof uses that there are at most `K+1` copies at the counter `K`.
- Whether a play that changes between the tapes can also reach the greatest value; `order_only` compares only plays that finish one name after the other.
- `H` at `ω^u` from ε₀ on.

Files: `scratch/a1.lean`, `a2.lean`, `a3.lean`, `assemble.py`, `AxC.lean`, `brute.py`; `build-summary.log`.
