# I-1 component 6 / front 4: the threshold calculus over a general base, a fragment closed under calls, and computable cofinality at S

2026-12-14 · Claude subagent, Candidate A. Continues A-R1015 (`I1-LOWER-BOUND-S-draft.md` §5,
blocking lemma) and A-R1001 (`DeepTermCompare3Threshold`, `DeepTermCompare3Cofinal`).
Rₙ correspondence, ClosedTypesHoward*, SigmaPlusTranslation* untouched.
Grades: PROVED (kernel-checked here), EXECUTED (`#eval` output), CONJECTURE.

## Files

All five files are new. No existing file was edited; none is in `Imports.lean`. Nothing committed.

| File | Lines | Content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/ThresholdGeneral.lean` | 414 | target 1: the threshold calculus over any epsilon base |
| `lean/LogicUnity/CrossRepo/DeepTermCompare5Base.lean` | 429 | the section base of a copy forest; tail states `FB`; computable rows `hstep` |
| `lean/LogicUnity/CrossRepo/DeepTermCompare5.lean` | 287 | target 2: fragment `InF5`, `nf5_spec`, `cmp5_spec`, `cmp5_rank` |
| `lean/LogicUnity/CrossRepo/DeepTermCompare5Cofinal.lean` | 363 | `move_inF5`, `lim_inF5`; target 3: `cofinal5`, `acc_code_of_acc_rows5`, `wo_S_of_bare_ranked5` |
| `lean/LogicUnity/CrossRepo/DeepTermCompare5Example.lean` | 40 | executable checks |

**Check.** `lake build LogicUnity.CrossRepo.DeepTermCompare5Example` completes (3,403 jobs).
`lake env lean` on each of the five files: no error, no warning. No `sorry`, `admit`, `native_decide`.
Every `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.

## 0. Summary

| # | Statement | Grade |
|---|---|---|
| 1 | Threshold calculus over any `EpsilonBase Φ`: `U_gen`, `pending_row_gen` (thmP), `limit_markers_gen` (thmL), `hier_Tf_gen`, with the general laws `thr_Hier`, `thr_MH`, `thr_row`, `thr_limit`, `thr_row_L`, `thr_limit_L` | PROVED |
| 2 | Copy-block operators over their section: limit count = next-value operator `L Φ 0`; successor count calibrates `f` with `deriv f = Φ` (`block_succ`, `cs_base`), nodes = nodes on `L Φ 0` one step later (`hier_of_cal`), marker agrees with `D Φ` above 0 (`thr_of_cal`) | PROVED |
| 3 | Fragment `InF5 ⊇` the call-tree terms of `bareUnit d`; computable `nf5`; `nf5_spec`, `cmp5_spec`, `cmp5_rank`; all values `< S` | PROVED |
| 4 | `InF5` closed under moves and limits: `move_inF5`, `lim_inF5` | PROVED |
| 5 | Cofinality through normal forms `cofinal5` (and `cofinal5_code`, the same with the decidable test `less (nf5c y) a = false`); transfer `acc_code_of_acc_rows5`; **`wo_S_of_bare_ranked5`** | PROVED |
| 6 | Values on terms InF4 rejects; move invariance; pending runs increase | EXECUTED |

Halting condition of the brief: target 3 is proved.

## 1. The threshold calculus over a general base (`ThresholdGeneral`)

`L Φ o` = next value of `veblenWith Φ o` above the argument. For `o ≠ 0` this is the least
common fixed point of `veblenWith Φ j`, `j < o` (`points_L`); for `o = 0` it is the next
value of `Φ` itself. That makes level 0 the natural place of the base operator: the A-R1001
calculus had `G 0 = succ` and needed `action 0` as a separate start. `D Φ = Delta (L Φ 0)`
calibrates `Φ` (`D_cal`, via `calibrate_next`), and `Relative.relative_main` gives
`U_gen`: `Hier (MH (D Φ) i) 1 = L Φ (1+i)` (`i` not a limit), `MH (D Φ) i = L Φ (1+i)` (limit).

`Tf Φ o τ c x = Hier (L Φ o) c (max x τ)`, now for all `o` including 0. Proved:

* `pending_row_gen`: `Hier (MH (Tf Φ o τ c) (k+1)) 1 = Tf Φ (o+(k+1)) (max τ c) 0`;
* `limit_markers_gen`: `MH (Tf Φ o τ c) l = Tf Φ (o+l) (max τ c) 0` (`l` a limit);
* `hier_Tf_gen`: `Hier (Tf Φ o τ c) d = Tf Φ o τ (c+d)`.

**General law (`Thr`).** `Thr h k τ`: `h = k` above `τ`, `h > τ` everywhere, `h` monotone and
expansive. Preserved by `Hier` and `MH` (`thr_Hier`, `thr_MH`). If `Hier k 1 = L Φ o`
(`o ≠ 0`) then `Hier h 1 x = L Φ o (max x τ)` (`thr_row`). At a limit `l`, `MH h l` equals
`MH k l` above `τ` and `MH k l (τ+1)` at or below it (`thr_limit`; needs `k` monotone, not
`h`'s base). The A-R1001 proofs of `thmP`/`thmL` become two applications of these, with
`delta_Tf`: `Delta (Tf Φ o τ c)` satisfies `Thr _ (MH (D Φ) j) (max τ c)` for the `j` with
`1 + j = o + 1`. The monotonicity of the base (`a0_mono` in A-R1001) is no longer used.

## 2. Copy forests as bases (`DeepTermCompare5Base`)

A copy-forest state `st` (A-R1015's `CS`) sits over `Φ = A (Kst st)` (closed coordinates,
then `e+1` zeros), and level `o` is the section `A (Ko st o)` (`veb_Ko`), so
`Hier (L Φ o) c y` is computable (`hstep`, from `iotaK`, `normA`, `nextK`; `hstep_spec`).
Two cases (`cs_base`):

* limit count: the operator is `L Φ 0` (`block_limit`, `eq_nxt`);
* successor count: it calibrates `f` with `deriv f = Φ` (`block_succ`, new: the successor
  branch of `VeblenLinkBlocks.block` with the disjunct made explicit). Then
  `Hier g (1+d) = Hier (L Φ 0) d`, but `Delta g` agrees with `D Φ` only above 0
  (`Delta g 0 = L Φ 0 0`, `D Φ 0 = Hier (L Φ 0) 1 0`). This is the residue of the
  "offset" in the A-R1015 conjecture: it does not vanish at finite counts, and it costs one
  extra state.

Tail states `FB`: `G` (the copy-forest operator), `T o τ c`, `P o τ c k` (pending run),
`Pb k` (pending run directly on a successor block, semantics `MH g (k+1)`). Transitions
`add`, `mark`, `apply`; specs `FB.add_spec`, `FB.mark_spec`, `FB.apply_spec`.

## 3. The fragment (`DeepTermCompare5`)

Forest states `FS`: `e3` (an `InF3` forest, `FOp3`), `cs` (copy forest), `tl` (copy forest
then a tail of nodes and node-only markers). A copy marker is admitted only after the empty
forest or a copy forest, with non-increasing depth (`FS.markC`); everything else is
admitted everywhere. `nf5` is a plain `def` (executable). `nf5_spec`: `nf5` is a valid code
with the term's value; forest states satisfy `FSInv`; body data as in `nf4_spec`.
`cmp5_spec`, `cmp5_rank`, `val_lt_svo5`.

EXECUTED (`DeepTermCompare5Example`), terms from the call tree of `bareUnit 0`
(copy forest `cf = mark nil (bare 1)`), all rejected by `InF4`, accepted by `InF5`:

| term | normal form |
|---|---|
| `bareUnit 0`; its copy move `unit nil (mark nil (node nil nil))` | φ(ω,0); φ(ω,0) |
| `unit nil (mark cf nil)` (pending run 1); its `mark0` move `unit nil (node cf nil)` | φ(1,0,0); φ(1,0,0) |
| pending runs 2, 3 | φ(1,1,0), φ(1,2,0) |
| `unit nil (mark cf (node nil nil))` (`Delta` marker, body value 1) | φ(1,ω,0) |

`cmp5` returns `eq` on both move pairs and `lt, lt` along the pending runs.

## 4. Closure and cofinality (`DeepTermCompare5Cofinal`)

`move_inF5`: a move keeps the fragment and does not raise the copy depth of a body
(`copy (bare d) nil ↦ node (bare d) s` lowers it by one or ends the copy head, `cbd_bd`).
`lim_inF5`: limits keep the depth of a body; the leaf limit of a marker repeats its body,
and a repeated copy body lands in the same block (`rep_mark_ok`, `markC_cs`, `markC_self`).

`cofinal5` is `cofinal3` on `InF5`: leaf call → the leaf; move → the moved root; limit →
`f (m+1)`. Every called root lies in `InF5`, so its code `nf5c y` is computed, and
`cofinal5_code` states the step with the executable test `less (nf5c y) a = false`.
`acc_code_of_acc_rows5` and **`wo_S_of_bare_ranked5`**: if every `root (bareUnit d)` is
ranked, `CodeLT3` is well-founded on all normal-form codes (order type S), with every root
of the call-tree induction inside the computable fragment.

**What is and is not new relative to A-R1015.** The theorem `wo_S_of_bare_ranked` was
already proved semantically. The new content is that the induction never leaves `InF5`, so
the route has the shape of A-R1001's Γ₀ theorem. As in `cofinal3`, the *correctness* of
the step still uses `Move.agree` (a move keeps the value) and `Lim.converges` (to know some
`m` exists); the witnesses themselves are syntactic (`u`, `f (m+1)`), and `m` can be found
by unbounded search on the decidable `less`. Also as in A-R1001: `less` is proved correct
through ordinal values, so the conclusion is provable directly (`wo_S`); the content is the
route.

## 5. Open

* CONJECTURE (paper level, as for A-R1001): formalized in RCA₀, `wo_S_of_bare_ranked5`
  gives "every `root (bareUnit d)` ranked ⟹ WO(S-notation)", hence theories not proving
  WO(φ(ω,0,…,0)) for all lengths do not prove those patterns ranked. The RCA₀ verification of
  `move_inF5`/`lim_inF5`/`nf5_spec` (primitive recursive, with value claims as Π¹₁ facts) is
  not written.
* The fragment stops at S: no `omega`, `om`, `kf`, copy heads with nodes under them (`deep`,
  `copyLeaf`), and no copy marker after a tail (these do not occur below `bareUnit d`).
  Extending the comparison past S (e.g. towards `D_S(F₀)(0)` of A-R1007) needs those.

## 6. Effect on I1-PROGRAMME

**Component 6.** The DeepItems comparator now covers a fragment closed under calls that
reaches S (`InF5`), with the A-R1001 threshold calculus over any epsilon base.
**Component 8 / front 4.** The S lower bound from ranked copy-head patterns now runs
through computable normal forms of every called root, as the Γ₀ bound of A-R1001 does.
