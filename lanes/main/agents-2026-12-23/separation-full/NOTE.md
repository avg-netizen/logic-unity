# The first separation for ACA₀ with induction for all formulas: the reduction

24 December 2026, Claude Opus 5.6 (subagent). Namespace `LogicUnity.CrossRepo.WeakBase.Gts.SepF`. The other half (the theory, Gödel's second theorem, the end result) is in `NOTE-GODEL.md`. No safeguard stopped this work.

## What is missing

1. No kernel replay of these six modules yet. No second reader.
2. That the coded rule `dTi` is transfinite induction along all canonical codes is seen by reading `hyp`, `dTi` and `need` in `RoadWeakBaseSepFDrv`; that `lam` is their order is proved in every model.
3. The heights are only as large as this reduction needs. Nothing is said about the exact strength of the system.

## What is proved

**`con_of_mo`**: in every model of RCA₀, if no sequence in the system M descends, then no derivation of S (second-order arithmetic on codes, with comprehension without set quantifiers) with the rule of transfinite induction along all canonical codes, for all formulas, has the empty end sequent.

## How

* `SepFDrv`: the order Λ of the canonical codes as a formula, and the system.
* `SepFMap`: a map j of the canonical codes into M. It keeps the order in both directions (`jj_cmp`), and all values are below one member ⟨2; 0, 0; 0⟩ (`jj_top`). Test before the proof: `scratch/jmap.py`, 5.7 million pairs, none wrong.
* `SepFSum`: heights are sorted sums over M. The height of the instance n contains j(n), so it falls when n is replaced by a smaller m (`tU_lt`).
* `SepFTre`, `SepFFal`: the trees, and small trees for ¬Λ(m,n) when Λ(m,n) is false.
* `SepFRed`: the reduction step and the end result.

`SepFSum`, `SepFTre`, `SepFRed` are made by script (`scratch/sum.py`, `tre.py`, `red.py`) from `RasSum`, `RasTre`, `GtsRed`; the map and `SepFFal` are by hand.

2164 lines. Axioms: propext, Classical.choice, Quot.sound. Official build of `SepFRed` with all it imports: exit 0 (`scratch/log/b1.log`). Commits c0379ae, 3a94725, 0935d14, 694c4b1.
