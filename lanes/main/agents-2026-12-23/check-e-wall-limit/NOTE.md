# Check of four unsigned modules on CLOSURE on E

25 December 2026, 00:18 to 00:25, Claude (Opus 5.6), subagent. Only compilation, axioms and statements; rows 5 and 26 of the blocked list were not worked on. No proof was read. No safeguard stop.

**Result: the four modules hold and are committed unchanged, as provisional. S_E = C_E stays open.**

## Source

`JointPinsClosureWallLimit`, `…TransfiniteEngine`, `…OmegaMulTower`, `…OmegaSqCompression`, written 24 December, 23:36 to 23:56, with the note `../e-wall-limit-omega-sq/NOTE.md` (23:56:55). **Author unknown.** No signature, no claim file and no memo in the inbox. Probably Antigravity (Gemini): the note has the form of `../e-native-sweep-handoff/NOTE.md` on the same target, which names Antigravity, and it speaks of that round's draft. That is a guess. No file changed between 23:56:55 and the commit (`scratch/sha256.txt`).

## Compilation

Official build of the four: 3966 jobs, exit 0; the compiled files were there already and matched the sources (Lake replayed them, nothing was compiled again). All 34 theorems with `#print axioms`: propext, Classical.choice, Quot.sound. No `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by`. No name clash with the 2241 modules of the last full build without the roots, and what they import (`scratch/scan.log`). The note says "0 warnings"; there is one (a deprecated name).

## Statements against the note

| Module | What is proved | Hypotheses | Agrees with the note |
|---|---|---|---|
| `WallLimit` | `stageOne_eq_coreLimit_of_limit_first_guard_wall`: S_E = C_E, **if** at every limit l < S_E of walls that is no wall itself the point m₀ is a wall, whenever m₀ < S_E. m₀ is the predecessor of the first point that l does not reach | well-order with `OmegaRegular`; the "if" is not proved | yes |
| | `guard_of_first_unreached`: m₀ is guarded, also guards l, and no point from l to below m₀ is guarded | l a limit of walls and no wall; l does not reach everything | yes; "unconditionally" in the note means: under these |
| | `wall_or_unguarded_limit_moved`, `gap_exact_first_guard_obstruction`: if m₀ is no wall, there are a limit point y* between l and m₀ and a row with least roof c₀ above m₀ that moves an entry between y* and m₀; a gap S_E < C_E gives such a place | the same; the second: S_E < C_E | yes |
| `TransfiniteEngine` | general transfer lemmas for ordinals (`agreeBelow_of_reach`, `reach_of_blocks_transfinite`, `wall_mul_add_iff` …) | as in the note: points closed under the step, blocks of walls below B | yes |
| `OmegaMulTower` | for all m, k: no point from L = ε₀·ω^(ω·(m+1)+k) to below W = L+ε₀·ω+ω·(m+1)+1+k is guarded, W is a wall, and the walls repeat after it (`LOmMK_eq`, `not_guard_LOmMK_lt_WOmMK`, `wall_WOmMK`, `wall_DOmMK_mul_add_iff`) | none | yes |
| `OmegaSqCompression` | the same for L = ε₀·ω^(ω²) and W = L+ε₀·ω+ω²+2 (`LOmSq_eq`, `WOmSq_eq`, `not_guard_LOmSq_lt_WOmSq`, `wall_WOmSq`, `wall_DOmSq_mul_add_iff`); the step is +2 here, not +1 (`not_wall_Q0_add_one`) | none | yes |

**Where the note says too much.** Section 2.1: deciding whether the configuration (y*, c₀) can occur "settles CLOSURE on E completely". Only one direction is proved: if it never occurs, S_E = C_E. That an occurrence gives a gap is not shown; nor is it shown that S_E = C_E makes every m₀ a wall. Section 2.2 (the step for ω^k, for ω^ω) is a pattern, not a theorem beyond ω².

## New against what is filed

Yes. Filed were the limits ε₀·ω^(ω+k) and ε₀·ω^(ω·2) (`GeminiClosureEOmegaAddKTower`, which the new modules import); these are the cases m = 0, and m = 1 with k = 0, and the walls agree. New: all ω·(m+1)+k, and ω². `WallLimit` sharpens `RoadClosureEWalls.gap_stuck`: there every guarded point from l on is stuck, here one named point is enough, and it is shown to be the first guarded one.

## Text for OPEN-TARGETS.md, section 4

Old: "So walls come arbitrarily close to ε₀·ω^(ω·2+1). Further limits are open; that walls come close to S_E is not known."

New: "The same holds for all finite m ≥ 1 and k: after ε₀·ω^(ω·m+k) the next wall is ε₀·ω^(ω·m+k)+ε₀·ω+ω·m+1+k; after ε₀·ω^(ω²) it is ε₀·ω^(ω²)+ε₀·ω+ω²+2, and the walls repeat (`wall_WOmMK`, `not_guard_LOmMK_lt_WOmMK`, `wall_WOmSq`, `not_guard_LOmSq_lt_WOmSq`, `wall_DOmSq_mul_add_iff`, author unknown, checked N:check-e-wall-limit). So walls come arbitrarily close to ε₀·ω^(ω²+1). Further limits are open; that walls come close to S_E is not known. In general one point is enough at each limit: S_E = C_E follows if, for every limit l < S_E of walls that is no wall, the last point m₀ before the first one that l does not reach is a wall whenever m₀ < S_E; m₀ is the first guarded point from l on (`stageOne_eq_coreLimit_of_limit_first_guard_wall`, `guard_of_first_unreached`, same source, same check). Whether m₀ is always a wall is open."

## Left

The four are in no root file and not in `MODULES.md`; they were not in the full build of 00:17. `JointPinsClosureNativeSweep` was not touched.
