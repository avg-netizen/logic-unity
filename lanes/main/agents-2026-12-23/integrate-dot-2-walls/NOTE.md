# Dot's round on WALLS3 (25 December): compared and filed; what is left

Claude (Opus 5.6), subagent, 25 December 2026, from 04:08. **30 modules `DotWalls3Transfinite*` built, statements compared with the memos, filed. None failed.** One module of our own, `RoadWalls3FirstRoof`, says what is left. No safeguard stopped this work.

## Missing

1. **`HardWallConverseN 3` is open.** The round describes pure R₃ below T·E·ω, not up to `coreBoundN 3`.
2. Only statements and definitions were compared, not the proofs. `RoadWalls3FirstRoof` has no second reader.
3. The comparison is a finite reduction on ordinals. It is not a program on notations. A program exists only for values below T·ω^ω (A-R2245 to 2251).
4. That H = L·ω + L (section 3) is a conjecture by analogy with order 2; nothing was tested.

Notation: hard wall = a point H with nothing at or below H in ≤₁ to a point above H. T = target of the first proper ≤₃-pair (A, T). C = `canonicalAnswer 2`. E = `boostLimit`, the least epsilon number above C (`boostLimit_gt_C`, `boostLimit_epsilon`, `boostLimit_le_every_larger_epsilon`). L = T·E. w(i) = `lhB R (coreBoundN 3) i`, the hard wall number i below the core. H = w(E). "Value" = value of a pattern of order 3 = member of `canonicalRange 3` = `PosMinSet R 3` (`posMinSet_eq_canonicalRange`).

## 1. What the round proves

All theorems hold for every pure presentation of R₃; hypotheses are only that (A, T) is the first proper ≤₃-pair, which determines T. Where the canonical presentation is needed this is said. No hypothesis is hidden in a definition; `WallStage` and `R3Bootstrap` are structures that are proved, not assumed (`boost_stage`, `boost_all`).

| Statement | Lean | Agrees with the memo |
|---|---|---|
| For 0 < a < E: T·ω^a is a ≤₁-minimal limit of hard walls, reaches in ≤₁ exactly to T·ω^a + T + w(a), and no smaller ≤₁-minimal point M reaches M + T + w(a). The end is a value | `boost_stage` | yes |
| This end is w(C·ω^a), for all a < E; w(C) = T; w(i) for i < C is the wall number i of order 2 | `boost_wall_actual_index`, `first_target_index`, `lhB_eq_lhValN_two_below_first` | yes |
| So every w(i), i < E, is computed by finitely many steps from the walls of order 2 and T | `WallEval.sound`, `WallEval.total` | yes |
| Every hard wall below L·ω, even below H, is a value | `local_hardWallConverse_root_omega`, `local_hardWallConverse_before_first_new_roof` | yes |
| Any x < y < L·ω: a finite reduction ends in "no relation", "only ≤₁", or a pair at or below T, where ≤₁ and ≤₂ are those of order 2 and ≤₃ holds only for (A, T) | `R3_compare_through_epsilon_root_omega` | yes |
| If x < y < c and x ≤₃ y ≤₃ c, then y ≥ L·ω | `rowThree_chain_middle_ge_epsilon_root_omega` | yes |
| E is a number of a wall; sup of w(i), i < E, is L; L is the least point in ≤₁ to H; L + H = H; H ≥ L·ω | `boost_frontier_in_domain`, `boost_frontier_is_wall_sup`, `boost_frontier_kappa_unconditional`, `boost_first_roof_absorbs_root`, `boost_first_roof_ge_root_omega` | yes |
| For every n ≥ 2: the least hard wall below `coreBoundN n` that is no value, if there is one, has an epsilon number as its number (canonical presentation) | `least_missing_wall_index_epsilon` | yes |

General lemmas for all orders n, usable elsewhere: `wallStage_succ`, `wallStage_limit`, `wallStage_indexed_general`, `indexed_tower_complete`, `indexed_tower_actual_index`, `stage_index_succ`, `stage_index_cofinal`.

Wording only: the header of `…GlobalCompare` still names the smaller interval of `…Compare`; "arithmetic evaluator" means a derivation on ordinals.

## 2. Against the old reopening condition: `[T·ω^ω, coreBoundN 3)`

- **Given:** a full description on [T·ω^ω, T·E·ω). Before, a least counterexample was only known to lie above T·ω^ω (A-R1530, 1546).
- **Not given:** everything from L·ω to `coreBoundN 3`. In numbers of walls: E is the next epsilon number after C, and C is the ordinal of Π¹₁-CA₀; the walls go on at least to κ₃ = `canonicalAnswer 3`, by citation at least the ordinal of Π¹₂-CA₀. So the described part is small, and the condition is not met.
- The method stops at E for a proved reason: the tower uses that the reach above T·ω^a is smaller than T·ω^a, and at E the wall H absorbs its own root, L + H = H.

## 3. What is left, exactly (`RoadWalls3FirstRoof`, our own)

1. `converse_iff_epsilon`: for n ≥ 2, `HardWallConverseN n` ⟺ w(i) is a value for every epsilon number i that is a number of a wall.
2. `converse_three_iff`: for n = 3 the same, only for i ≥ E.
3. The first case is H = w(E). Take the pattern x < a < t < y with x ≤₂ y and a ≤₃ t; v = its value.
   - `nested_ge`: such a y is at least L·ω. Below L·ω no ≤₂-pair has a proper ≤₃-pair strictly inside.
   - `first_roof_gt`, `first_roof_le_nested`: **L·ω < H ≤ v.**
   - `first_roof_eq_nested`: if no hard wall lies strictly between L·ω and v, then H = v, so H is a value.
   - `next_missing`: then a least counterexample has an epsilon number above E.

**Next statement: no hard wall lies strictly between L·ω and v.** Conjecture: H = v = L·ω + L, with L·ω ≤₂ L·ω + L. In order 2 this is what happens at ε₀: the wall number ε₀ is ε₀·ω + ε₀ (`lhVal_eps0`). Two parts then: L ≤₁ L·ω + L (a lower bound for H), and L·ω ≤₂ L·ω + L (an upper bound for v; A and T have copies between L·ω and L·ω + L).

**Does `HardWallConverseN 3` get nearer?** In form yes: only epsilon numbers from E on are left, and the first case is one statement on four points. In substance little: a yes for H moves the first open case to the next epsilon number, and many more follow. A proof needs a law for all epsilon numbers at once. The case of H is worth doing as the test of such a law. Not more steps of the present tower.

## 4. Filing

* 30 modules in `lean/LogicUnity/CrossRepo/`, byte for byte as in the inbox (`scratch/sha256.txt`), no repair; the inbox is untouched; copies of the 17 memos in `memos/`.
* No `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` (text search). No name clash (`scratch/clash.log`). Build and axioms of all constants: `scratch/build-summary.log`; `scratch/AllWalls.log` (31 modules, 354 constants, only `propext`, `Classical.choice`, `Quot.sound`).
* They use no module of the inbox outside this round.
* End module for the root files (no root file was changed): `RoadWalls3FirstRoof`, which imports all 30.
* Page texts: `texts.py` (check; `--show`; `--apply` for the main thread); log paragraph `LOGTEXT` there.
