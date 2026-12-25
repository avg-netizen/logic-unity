# kt-upper: note

25 December 2026 · Claude (Opus 5.6), two subagents (lane F: K⁺, both directions of the equivalence; lane B: the separation from K)

**Missing:** no second reader. The modules are in no full build yet. Not known: whether all three members w₀, w₁, w₂ are needed; only that they cannot all be left out. Nothing is proved about order types.

**Result** [Lean; axioms propext, Classical.choice, Quot.sound; no hypothesis]. K⁺ (`Ktp.Kp`, sentence `kpSent`) is the system K of `kt-order` with three further members w₀, w₁, w₂ of stage 4.
- `Uni.kt_iff_kp`: RCA₀ derives that KT(Σ) (`ktSent`) is equivalent to "no sequence in K⁺ descends". The directions: `Uni.kt_kp_prv`, `Uni.kp_kt_prv`. `Uni.kt_model`: the same in every model of RCA₀, also a nonstandard one.
- `Gts.OrdCG.full`: ACA₀ with induction for all formulas derives neither `kpSent` nor `ktSent` from `kkSent`, the well-order of the short K. So the equivalence needs a longer system than K.
- `Gts.OrdCG.tkk_kp`: with transfinite induction along K for all formulas this theory derives `kkSent`, and not `kpSent`; by `tkk_none` also not `ktSent`.
- `Ktp.kk_w0`: each member of K is below w₀. `Std.kpSent_nat`, `Std.kkSent_nat`: both sentences are true on ℕ.

With this, each row of the ladder (summary, point 7) has both directions in Lean over RCA₀.

**Modules** (`lean/LogicUnity/CrossRepo/`):

| Module | Content | Hand proof |
|---|---|---|
| `RoadWeakBaseKtUpLow` | K⁺, `kt_kp_prv`, `kp_kk_prv` | sections 1, 2 |
| `RoadWeakBaseKtUpName` | names, `quo_memT`, `mem_topT` | section 3 |
| `RoadWeakBaseKtUpVal` | values, `bd_A`, `V_quoT`, `nm_topT`, `kp_V` | sections 4, 5 |
| `RoadWeakBaseKtUpSen` | `kt_of_kp`, the sentences | section 6 |
| `RoadWeakBaseKtUpCTop` | K below w₀, truth on ℕ | section 1 |
| `RoadWeakBaseKtUpC*` (ten more) | the separation; made from `KtOrdB*` by `scratch-c/gen.py` | |

**The hand proof had no gap.** Two things are done differently in Lean: the value is defined for every name, also for those that do not occur (`om`), and "an n = 4 name with a tree in its set has a constant" is `V_of_mem`.

**Test by program:** `scratch/upper_k.py 200 1000 7`, log `scratch/log/upper_k.log`, no failure; the wrong variants fail (PROOF.md, section 7).

**Build:** official, on the main machine, 25 December; extracts in `scratch/log/build-end.log`, `build-c-end.log`. No name clash (`scratch/clash.py`).

**Pages:** `texts.py` (check only; `LOGTEXT` for the log).
