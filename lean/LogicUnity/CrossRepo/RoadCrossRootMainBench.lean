import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOrder
import LogicUnity.CrossRepo.RoadCrossRootMainBenchZero
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMove
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
import LogicUnity.CrossRepo.RoadCrossRootMainBenchGuard

/-!
# The benchmark test: table level × part

`RoadCrossRootMainBenchDef` states the test. The first five columns make up `Level.Passes`; `Front` is the second score.
Hypotheses: none, unless F is written (Laver's F total, `Leveled`).

| level | Occ | Least | Compare | Agree | Recover | Front |
|---|---|---|---|---|---|---|
| stage 0, `zero` | `zero_occ` | `zero_uniform` | `zero_uniform` | `zero_uniform` | `zero_recover` | `Passes.front` |
| order calculus, `order` | `order_occ` | `order_uniform` | `order_uniform` | `order_uniform` | `order_recover` | `Passes.front` |
| decomposed patterns with sums, `decomp` (in `RoadCrossRootMainBenchExpDef`, not imported here) | `decomp_occ` | `decomp_uniform` | `decomp_uniform` | `decomp_uniform` | `decomp_recover` | `Passes.front` |
| patterns with products by marks, `fin` (in `RoadCrossRootMainBenchFinDef`, not imported here) | `fin_occ` | `fin_uniform` | `fin_uniform` | `fin_uniform` | `fin_recover` | `Passes.front` |
| patterns with order, sums, products and powers by marks, `prd` (in `RoadCrossRootMainBenchPrdDef`, not imported here) | `prd_occ` | `prd_uniform` | `prd_uniform` | `prd_uniform` | `prd_recover` | `Passes.front` |
| finite closed sets for order, sums, products and powers by marks, `pcl` (in `RoadCrossRootMainBenchPclDef`, not imported here); the level says little: if a term with an exponent occurs, all copies are renamings of one copy (`pcl_rigid` in `RoadCrossRootMainBenchPclSub`) | `pcl_occ` | `pcl_uniform` | `pcl_uniform` | `pcl_uniform` | `pcl_recover` | `Passes.front` |
| finite closed sets with free letters, `frl` (in `RoadCrossRootMainBenchFrlDef`, not imported here); recovery is for the maps `Move`, more than the renamings of seeds (`move_iff`); the patterns do not see the measure: least copies have no seeds (`frl_seedless`), and every pattern occurs in every world (`frl_occurs`) | `frl_occ` | `frl_uniform` | `frl_uniform` | `frl_uniform` | `frl_recover` | `Passes.front` |
| the same without a sign for ω, `fro` (in `RoadCrossRootMainBenchFrlRaw`, not imported here) | from `fro_front` | fails with two seeds: `fro_not_least` | fails with two seeds, by `Compare.least` | fails for one world with two seeds twice, by `agree_self` | `fro_recover` | `fro_front` |
| finite closed sets with free letters and "same seed", `sds` (in `RoadCrossRootMainBenchSdsDef`, not imported here); the level says nothing about the measure: the patterns see only the number of seeds (`sds_occurs`, `sds_shows`) | `sds_occ` | `sds_uniform` | `sds_uniform` | `sds_uniform` | `sds_recover` | `Passes.front` |
| one mover, `oneMover` | along ω^r and from ω^ω on: `movers_occ_pow`, `movers_occ_high`; along every infinite α: `movers_occ_all` (in `RoadCrossRootMainBenchMfrFront`, not imported here) | fails: `oneMover_not_least` | fails: `oneMover_not_compare` | fails: `oneMover_not_agree` | fails along ω for the increasing maps: `oneMover_not_recover`; else open | along ω: `movers_front`; along every infinite α: `oneMover_front` (in `RoadCrossRootMainBenchMfrFront`, not imported here) |
| valid tapes, `charts Valid` | F: `charts_occ` | fails under F: `valid_not_least` | fails under F: `valid_not_compare` | fails under F: `valid_not_compare` | open | F: exact finite list, `charts_front`; computable: `valid_front` (in `RoadCrossRootMainBenchOccFront`, not imported here) |
| Mixed, base ε | F: `mixed_occ`, with `mixedOcc : MixedOcc` (in `RoadCrossRootMainBenchOcc`, not imported here) | open: `MixedLeast`; the stem: `stem_least_copy` | of ranks: `mixed_compare`; of least charts: open | of ranks: `mixed_agree`; of least charts: open | open | F: `mixed_front` (in `RoadCrossRootMainBenchOccFront`, not imported here) |

`benchmark` collects the main cells.
-/

namespace LogicUnity.CrossRepo.MainBench

/-- **The state of the test**: stage 0 and the order calculus pass; patterns with one mover do not, and along ω they have
the second score. -/
theorem benchmark : (zero.{0}).Passes ∧ (order.{0, 0}).Passes ∧ ¬ (oneMover.{0}).Passes ∧ (oneMover.{0}).Front om :=
  ⟨zero_passes, order_passes, oneMover_not_passes, movers_front single single_comp⟩

end LogicUnity.CrossRepo.MainBench
