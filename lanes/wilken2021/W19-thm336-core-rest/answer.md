W19 did not reach full unconditional Theorem 3.36: `core_rest` and the `thm_3_36_full` exports are not proved. Everything except Thm. 3.20 case 4.2 is now closed, though. The theorem is reduced to a single remaining obligation, `CoreRest42`, and `thm_3_36_full_of_rest42` proves all five clauses of 3.36 from it.

**Closed this round, with no conditions, on all of `λ-TS`:**
- **Case 3** (`core_case3`): both TS-membership of `α⌢sk_{β₂}(β₁)` and the lift `ts(x·β') = α⌢β`.
- **Case 4 with `n₀ = 0`** (`core_case4_zero`): `ts(β) = α⌢β` at every fixed point of `o`. The key new lemma is `tsBase_step_of_single`, the converse of W17's base-change result.
- **Case 4 order drop** (`case4_lex`): the recursive call is `<lex`-below `α⌢β`. It rests on a new lemma, `tsAt_bnd`: every non-last entry of `tsτ(a)` is `< a`, for any `τ` and `a`.
- **Umbrella corollaries**: `thm_3_36_2_snoc_case3`, `thm_3_36_2_case4_zero` and `thm_3_36_1_lift_case3`.

**Still open: `CoreRest42`** (case 4 with `n₀ > 0`, needing both TS-membership and the lift). The lift needs Lemma 3.7(3) of [59]: `mts` is the lexicographically *largest* μ-covering. The paper calls this "immediate", but it rests on localization laminarity, and Lean only has the length-minimality of `mts`. The report gives a concrete route for the TS-membership half using existing lemmas, and states Lemma 3.7(3) as the separate target for W20. The §3.3 bonus was not started.

**Verification:** the build command you specified finishes with `Build completed successfully (3765 jobs)`.
- The six new files have 0 errors and 0 warnings.
- There are 74 `#print axioms` lines, one per public theorem. 73 print exactly `[propext, Classical.choice, Quot.sound]` and one prints `[propext, Quot.sound]`.
- There is no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.
- I edited no W1–W18 file and not `lakefile.toml`, ran no git commands, and deleted nothing.

I also added this round's Lean pitfalls to the build-notes memory file.

Files are in `lean/LogicUnity/CrossRepo/`:
- `Wilken2021Thm336Rest.lean`
- `Wilken2021Thm336RestSk.lean`
- `Wilken2021Thm336RestCase3.lean`
- `Wilken2021Thm336RestCase3Lift.lean`
- `Wilken2021Thm336RestCase4Lex.lean`
- `Wilken2021Thm336RestCase4Zero.lean`

The report is `lanes/wilken2021/W19-thm336-core-rest/REPORT.md`.
