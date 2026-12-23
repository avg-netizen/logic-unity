# Tapes with a rank outside `OrdA`, and the tapes reached from `OrdA`

New modules: `RoadCrossRootOpsReachEx` (the literal tapes), `RoadCrossRootOpsReach` (the class), `RoadCrossRootOpsReachComp` (search and comparison). `S` below is `(0,1,2,3,4)/2 (0,1,2,3,4,5)/3` after the base. H is the height of the ε-base, C the constant `coreBound`.

## 1. `farQ` [Lean]

**`farQ_spec`**: `farQ` (13 rows) is valid, **has the rank ε_(C+2)**, and is outside `OrdA`. It is the first limit call of `farP`, which is in `OrdW` and has the rank ε_(C+ω) (`farP_rank`). So the answer no of `Comp.ordA_test` occurs on a valid tape with a rank.

The rank is exact, and no limit clause had to be decided: the first nine rows are a block of rank C (`coreU_block`), and the other four are two ε-jumps, for which `Block.next` is an old theorem. With one jump, the first 11 rows have the rank ε_(C+1) and are outside `OrdA` too (`farR_block`, `farR_out`, `farR_reach`).

## 2. The class of the reached tapes [Lean]

`FarA P`: some tape of `OrdA` reaches `P` by calls. `OrdF`: the closure of `FarA` under isolated sums, ω-pointers and unary calls backwards.

| | `FarA` | `OrdF` |
|---|---|---|
| contains `OrdA`, and is larger | yes (`far_spec`, by `farQ`) | yes |
| valid tapes only, ranks below H, every ordinal below H occurs | yes (`far_spec`) | yes (`ordF_spec`) |
| closed under all calls | yes, by definition | yes (`ordF_spec`) |
| closed under sums, ω-pointers, unary calls backwards | **not known** | yes, by definition |
| recursively enumerable (`REPred`) | yes (`far_re`) | yes (`ordF_re`) |
| decidable, also on ranked tapes only | not known | not known |

- `ordF_least`: `OrdF` is the least class over `OrdA` that is closed under all calls and the three operations.
- For `FarA` itself: the left part of a sum and the body of an ω-pointer in `FarA` are in `FarA` (`far_left`, `far_body`); a stable tape of `OrdA` plus a tape reached from an isolated tape of `OrdA` is in `FarA` (`far_right`). A sum whose left part is only reached is the open case. Whether `FarA` = `OrdF` is open.
- The class brings no new ranks.

## 3. Comparison [Lean]

**`compare_far`**: one partial recursive comparison of ranks. Every answer is right and says that both tapes have ranks. It halts exactly on
1. the pairs with `Comparable`, as `compare_ranks`;
2. `SameRoot`: two tapes reached from one tape over a block of `OrdA`;
3. `Under`, in either order: P is reached from S, Q reaches T, Q is in `FarA` or is T, S and T are `Comparable`, and the rank of S is below that of T, or equal to it if S stands over a block of `OrdA` and P has another rank.

- For 2 I used `BOPath.earlier_iff`, not `tame_compare`: that compares only names, that is tapes with a successor rank. `earlier_iff` compares any two results, but wants a `Root` (stable, no call by rule 2 below it); tapes over blocks are roots.
- `farQ_pairs`: `farQ` is in the domain with every tape of `OrdW` whose rank is below C or at least ε_(C+ω), and with every tape reached from `farP`. `farQ` is in neither of `OrdW`, `NamedC tabS`.
- **Weak**: it is not shown that `Comparable farQ R` fails for some R, so it is not proved that the domain is larger than that of `compare_ranks`; `Comparable` also allows a name (`HasN tabS`), and I know no theorem that a tape with such a name is in `NamedC tabS`. All pairs of `FarA` are not claimed.

## 4. How small?

**Seven rows** [Lean, `sevenT_spec`]: `S (0,1,2,3,5,6)/3 (4,5,6,7) (3,4,7,8)` is valid, stable, has the rank ω^(ω³), and is outside `OrdA`. With `(0,1,2,7,8,9)/3` after it, eight rows, the rank is ε₀ (`eightT_spec`), also outside.
Ranks: the first six rows have the rank ω³ (one call by rule 5 leads to a wide block, `block_back`); the seventh row makes a^a of a (`Block.diagonal_rank`), the eighth closes to the next epsilon number (`Block.advance`).

- **I do not know whether these two tapes are in `FarA` or `OrdF`.** The smallest outside tape that I know in `FarA` has 11 rows (`farQ.take 11`). So small tapes with a rank outside `OrdA` come here from block theorems, not from calls.
- [computation] No tape with at most six rows over the stem with linked rows is outside `OrdA` (all 25 were found inside). With at most six rows only other tapes are left, among them the four of `Count.out4`, whose ranks are open (`Open.FourRanked`); nothing here speaks for or against them.
- [computation] From 401 and 291 known leaves of `OrdA` (lists of the note `class-map`), prefixes with at most 10 rows of their calls, one level and two levels deep, indices 0 and 1, calls with at most 24 rows in the second case: none is outside `OrdA`.
- [computation, not finished] Longer tapes of `OrdA` over `sevenT`: I stopped the run `Up` before its end; until then it had printed no tape of `OrdA` over `sevenT`, and some tapes whose own search did not finish. So this says little.
- No lower bound is claimed (entry 15 of the blocked list was not touched), nor anything on limit clauses over chain bases (entry 14) or first limit tapes (entry 16).

## Checks

Official build of the three modules: 6593 jobs, exit 0, peak 1.2 GB (`scratch/build-summary.log`). Axioms of 18 theorems (`scratch/AxReach.lean`): propext, Classical.choice, Quot.sound only. Programs that found the tapes: `scratch/{E1,E3,Small,Jmp,Eps,St}.lean` over `Pre.txt`; they prove nothing.

## Sentences for shared files (not edited here)

- `EXPOSITION.md`, where the classes are compared: "Not every valid tape with a rank below H is in `OrdA`: a tape with 7 rows and the rank ω^(ω³) is outside [`sevenT_spec`], and so is a tape with 13 rows and the rank ε_(C+2) that a tape of `OrdW` calls [`farQ_spec`]. The tapes reached by calls from `OrdA` form a larger, recursively enumerable class with the same ranks [`far_spec`, `far_re`]."
- `ROADMAP.md`, CROSS-ROOT: the search for names on all valid tapes has to cover tapes outside `OrdA`; examples as above.
