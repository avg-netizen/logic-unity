# restriction-table: the restriction theorem for each level and each number of points

24 December 2026 · Claude (Opus 5.6), subagent. Paper proof: `PROOF.md`. Thirteen modules `lean/LogicUnity/CrossRepo/RoadWeakBaseRet{Wo,One,Mul,Fix,Dep,Sen,Typ,Nam,Box,Mrg,Low,Clo,Cse}.lean`.

## Errors and missing things first

1. **No second reader yet** for any of these modules or for `PROOF.md`. Same author for definitions, statements and proofs.
2. **To read first**, because they are new definitions: `WOm`, `EM`; for the closed sets `Hl`, `Tyc`, `Ptn`, `ResC`, `WOc`, `WOcs`, `WOcq`; the formulas `womF`, `resF`, `resMF`, `rebFF` and `fPat`, `fHl`, `fTyc`, `resCF`, `wocF`.
3. **m = 0 at the level of the closed sets is left out.** `ResC 𝔐 0` speaks about the empty tuple, and the equivalence is stated for m ≥ 1 only (`retC_iff` has the hypothesis 0 < m). Whether it holds for m = 0 was not examined.
4. **Sentences:** one for each level with one number m, m a variable. For `retF_all`, `retC_std` and `retC_all` there is none.
5. **Not in the table:** several maps at once, and maps at the level of the closed sets of section 3.
6. **Error in an own plan, corrected before the proof:** marks were taken as fixed by the type. They are not: a copy may rename them, keeping their order, successive ones and the first one. So the lower bound must first remove the gaps between the marks.
7. **Correction to the page:** it said that the list for β + ξ must depend on the well-order *and on β*; until now only the first had been proved (`Ref.no_common`). The second is proved now: `Ret.no_common_base`.
8. A property is a *set* of types of the model, as in `ResB`. The derivations in RCA₀ exist by the completeness theorem; none is written down. Nothing here is about consistency strength or independence, and nothing is called new.

## Result [Lean, every model of RCA₀]

m is a number of the model, possibly nonstandard. WO(m): "ω^(ω·m) is a well-order" (`WOm`). WO_c(m): "N(ω·m) is a well-order", N(X) the names with sums and marks (`WOc`). New theorems are bold.

| Level | one standard m ≥ 1 | one number m ≥ 1 | all m |
|---|---|---|---|
| ω^X, no map | WO(ω^ω), `Res.res_iff` | **WO(m), `Ret.ret_iff`, `Syn.ret_prv`** | WO(ω^(ω²)), `Rea.rea_iff` |
| ω·ξ | WO(ω^ω), `Res.resM_iff` | **WO(m), `Ret.retM_iff`, `Syn.retM_prv`** | WO(ω^(ω²)), `Rea.reaM_iff` |
| β + ξ, β with at most n terms, n standard | WO(ω^ω), `Ref.rebF_iff` | **WO(m), `Ret.retF_iff`, `Syn.retF_prv`** | **WO(ω^(ω²)), `Ret.retF_all`** |
| β + ξ, all β, m = 1 | WO(ω^ω), `Ref.rebM_one` | – | – |
| β + ξ, all β, m ≥ 2 | BΣ⁰₂ + WO(ω^(ω²)), `Ref.rebM_iff` | the same, `Ref.rebM_iff` | the same, `Reb.reb_iff` |
| closed sets of names N(X) | **WO(N(ω)), `Ret.retC_std`** | **WO_c(m), `Ret.retC_iff`, `Syn.retC_prv`** | **WO(N(ω²)), `Ret.retC_all`** |

One rule covers all rows but those with all β: for m points the theorem says that the names over ω·m are a well-order, for all m that those over ω² are one. For standard m ≥ 1, WO(m) is WO(ω^ω) (`wom_std`) and WO_c(m) is WO(N(ω)) (`woc_std`); so the first column is a case of the second.

*Other theorems of use elsewhere:* `sum_wo`: if the names over E₀ and over E₁ are well-orders, so are those over E₀ followed by E₁. `wo_emb`: an increasing function of the model carries this back. `mrg_lt`: merging with a fixed list keeps strict order. `hull_min`: the closed set given by `hull` is the least one.

## Checks

- Official build of all modules, exit 0. Kernel replay with `leanchecker`: `scratch/replay.log`.
- `scratch/AxAll.lean` prints the statements of the ten theorems `Ret.*` and the axioms of all fourteen names on the page: propext, Classical.choice, Quot.sound.
- No `sorry`, no `native_decide`, no new axiom. No existing module was changed.

## Suggested texts

`ROADMAP-DETAILS.md`, in the paragraph "Strength of the level with one named map". **Old** (once):

> `srv_ini'` in N:audit-combined-17), but in general not for two well-orders with the same name β (`no_common`) [Lean, `RoadWeakBaseRef*`, second reader N:audit-combined-17, `lanes/main/agents-2026-12-23/restriction-fixed/NOTE.md`].

**New:**

> `srv_ini'` in N:audit-combined-17), but in general not for two well-orders with the same name β (`no_common`) [Lean, `RoadWeakBaseRef*`, second reader N:audit-combined-17, `lanes/main/agents-2026-12-23/restriction-fixed/NOTE.md`], nor for two β over the one well-order ω (`no_common_base`). For one number m of the model, also a nonstandard one, the theorem is "ω^(ω·m) is a well-order": without named maps (`ret_iff`), for ω·ξ (`retM_iff`), and for β + ξ and β with at most n terms, n standard (`retF_iff`); each as a sentence with m as a variable (`ret_prv`, `retM_prv`, `retF_prv`). For the closed sets of names with sums and marks it is, for m ≥ 1, "N(ω·m) is a well-order" (`retC_iff`, `retC_prv`), for standard m ≥ 1 "N(ω) is a well-order" (`retC_std`), for all m together "N(ω²) is a well-order" (`retC_all`) [Lean, `RoadWeakBaseRet*`, no second reader, `lanes/main/agents-2026-12-23/restriction-table/NOTE.md`].

`ROADMAP.md`: no change needed for the content; if the restriction theorem is mentioned in the line on the weak base, one half-sentence: "for each number m of points it is the well-order of the names over ω·m".
