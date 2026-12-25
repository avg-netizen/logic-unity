# fu-upper, fu-upper-lean: note

24 December 2026 · Claude (Opus 5.6), subagent

**Missing:** no second reader. The modules are not in the full build of 22:26. Not proved: that `fuSent` does not follow from `ntSent` (needs mgSent ⟹ ntSent, claim `gamma-upper`; `Gts.OrdAG.full` starts from the well-order of M_Γ); the converse for K, that the well-order of K gives KT(Σ), is only the sketch in `../fu-order/PROOF.md`, section 4.

**Result** [Lean; axioms propext, Classical.choice, Quot.sound; no hypothesis]:
- `Uni.ft_fu`: RCA₀ derives: if no sequence in F descends, then Kruskal's theorem holds for all terms over c, g, h, k, f. `Uni.fu_iff_ft`: the two are equivalent over RCA₀. `Uni.fu_model`: the same in every model of RCA₀, also a nonstandard one.
- `Gts.OrdBG.full_fu`: ACA₀ with induction for all formulas derives neither `ktSent` nor `kkSent` from `fuSent`.
- `Gts.OrdBG.full_cov`: nor from `covSent`, the covering of all recognized tapes, or from `ntSent`. This was not in the order; it follows because RCA₀ derives both from `fuSent`. The pages called it open for `covSent` and KT(Σ).
- `Gts.OrdBG.tft_fu`: with transfinite induction along F for all formulas this theory derives `fuSent`, and neither `kkSent` nor `ktSent`.

**Modules** (`lean/LogicUnity/CrossRepo/`):

| Module | Content | Hand proof |
|---|---|---|
| `RoadWeakBaseFuUpName` | names, `quo_mem5`, `mem_top5` | section 3 |
| `RoadWeakBaseFuUpVal` | values, `A2_ge`, `bd_A`, `V_down`, `V_quo5`, `nm_top5`, `ft_V` | sections 4 to 6 |
| `RoadWeakBaseFuUpSen` | `fu_of_ft`, the sentences | section 7 |
| `RoadWeakBaseFuUpSep` | the separations | |

**The hand proof had no gap.** Each step went into Lean as written in `PROOF.md`; the only lemma added is `ins_eq` (equal atoms put into the same sum give ≡), used in (2c). `FuUpName` and `FuUpVal` are ports of `SwapOrdName` and `SwapOrdVal`, made by `scratch/port.py`, `portv.py`; `scratch/ports.py` writes the other two. Nothing from `cover-upper` or `gamma-upper` is used.

**Test by program:** `scratch/upper_f.py 160 1000 6`, log `scratch/log/upper_f.log`: 13,307 steps, all 38 cases of kind, symbol and number of free places, no failure. Five of the six kinds of wrong variant fail as they should; leaving the seed out of A₀ does not fail, so the test does not show that it is needed.

**Build:** official, on the main machine, 24 December, 23:13 and 23:15 (the last module once more, with `full_cov`): "Build completed", extract in `scratch/log/build-short.log`. No name clash (`scratch/clash.py`).

**Pages:** `texts.py` (10 texts, check only; `LOGTEXT` for the log).
