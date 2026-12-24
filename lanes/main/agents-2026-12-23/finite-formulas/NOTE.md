# finite-formulas: tapes, print, the parser and the canonical codes by one formula in all models of RCA₀

Target: one formula each, for all models of RCA₀, for the functions of `RoadWeakBaseTap{Row,Parse,Legal}`, so that the final theorem about canonical codes becomes a sentence of second-order arithmetic.

## 1. What is weak or missing

- **The sentences are not here.** This folder gives the formulas for "U is a canonical code", "U is before V", "U is recognized", "U is covered by V". The sentences and their derivability in RCA₀ are the target `finite-linear` (`RoadWeakBaseLinCod`).
- **The formulas are not bounded.** A function given by recursion is defined by "there is a set X that is a function, X(z) = T X z for all z, and X(x) = y". That the canonical codes are a Δ⁰₁ set of each model is a separate fact, already proved (`cod_mem`, `RoadWeakBaseTapLegal`).
- **The formulas are not printed.** They exist as Lean terms, with a proof of what they say in each model (`sat`). Nobody has read them as formulas, and that is not necessary: `sat` is the only thing used.
- `dcLt` is the formula for the order of the sources, not of the canonical sources; that both orders agree is `cLt_iff` (`RoadWeakBaseFinLin`), a theorem of each model.
- Models are in universe 0. For derivability this is enough (completeness, `prv_iff`).
- No second reader yet. To read: the types of `dCod`, `dcLt`, `dRcg`, `dCov` (four lines), and `Df`, `Sat` in `RoadWeakBaseLinDfn`, `RoadWeakBaseSyn*`. The other definitions need no reading, because the types state what they define.

## 2. Method

By the agent of `finite-linear`: `Df P` is a formula with a proof that it says P in every model; `DfF F` is the same for the graph of F (value = variable 0). A recursive function needs two facts: the clause F = T F for all arguments, also for numbers that are no codes, and locality: T uses F only at arguments of smaller size. Both come from the proofs in `RoadWeakBaseTap*`.

| Function | Size | Clause from |
|---|---|---|
| T_k(j) | k | `Tb_ex` |
| rows of a word | the word | `wr_ex` |
| R_k(p) and the list of rows, as one pair | the source | `RR_ex`; locality `src_congr`, `mp_lt` |
| stream | the rest V of the tape | `St_ex`; locality `fir_congr`, `drp_lt` |
| D(m,k,P) | m | `DD_def`; locality `mkS_congr`, `pd_lt` |

For D the clause uses the set {(Q, D(m−1,k,Q)) : Q ≤ P}, coded by a number (`mkS`); its formula has the function X as a parameter.
The first value ≠ 0 below a bound (`fir`) is defined by its property `IsFir`, which has at most one solution.

## 3. Results (modules `LogicUnity.CrossRepo.…`, namespace `LogicUnity.CrossRepo.WeakBase.Uni`)

| Module | Name | Line | Content |
|---|---|---|---|
| `RoadWeakBaseForRow` | `DfF.fir`, `dfTak`, `dfDrp` | 23, 35, 41 | first value ≠ 0; first i entries, the rest |
| | `dfTb` | 97 | the bases T_k(j) |
| | `dfWr` | 113 | the rows of a word |
| | `dfRR` | 144 | the rows R_k(p) |
| `RoadWeakBaseForParse` | `dfSt` | 29 | the stream |
| | `dfMv`, `dfDD` | 79, 87 | a move; D(m,k,P) |
| | `dfPrs`, `dfPrt`, `dfSrcT` | 95, 97, 98 | parser, print, source of a tape |
| | **`dCod`** | 103 | "U is a canonical code" |
| | **`dcLt`** | 105 | "U is before V" |
| | `dRcg`, `dCov` | 108, 110 | "U is recognized", "U is covered by V" |

Both modules together have 258 lines. From other targets: `dapp`, `dnth`, `dleng`, `dmns`, `dsrc`, `dmp…`, `dmov`, `drai`, `dcan`, `dsh`, `dsLt` (`RoadWeakBaseFos*`), `dEmb` (`RoadWeakBaseLinTree`).
No step needed a principle beyond RCA₀, and no existing module was changed.

## 4. Checks

- Official build: completed, 5881 jobs, exit 0 (`scratch/build-summary.log`).
- Axioms of all 60 definitions: propext, Classical.choice, Quot.sound (`scratch/Ax.lean`, `Ax.log`). `scratch/Stub.lean` has stand-ins declared as axioms; it was used only for drafts and nothing in the library imports it.
- Kernel replay of both modules: exit 0, at most 1254 MB (`scratch/kernel.log`).

## 5. Suggested text

`ROADMAP.md`: nothing from here; the row FINITE PROOF changes with the sentences of `finite-linear`.

`ROADMAP-DETAILS.md`, old (occurs once):
> The theorem as a sentence for `rca_prv` is open.

New, if the sentences are not yet accepted; otherwise put the first sentence before the text of `finite-linear`:
> For rows, print, the parser, the canonical codes, their order and covering there is one formula each that defines them in every model of RCA₀ (`dfRR`, `dfPrt`, `dfPrs`, `dCod`, `dcLt`, `dCov` in `RoadWeakBaseForRow`, `RoadWeakBaseForParse`) [Lean, not audited, `lanes/main/agents-2026-12-23/finite-formulas/NOTE.md`]. The theorem as a sentence for `rca_prv` is open.
