# CROSS-ROOT — literal occurrence translates exactly rank C on Mixed inputs; the Mixed translation above C is not done

21 December 2026 · Claude lane (Fable 5.2), `lanes/main/agents-2026-12-21/cross-root` · [Lean] Candidate A · Components 3, 4, 5, 6 · no A-R number taken

**The first deliverable is not met.** A translation is proved for rank C and for every tape that is a proper prefix of a node in a cone of the chain. For every recognized Mixed input of rank above C, the method used here provably never halts, and the reason is structural: no chain name of such a rank names a Mixed tape. This is the failure of one construction. It says nothing about whether the translation is computable.

Modules: [RoadCrossRootLiteral](../../../../lean/LogicUnity/CrossRepo/RoadCrossRootLiteral.lean), [RoadCrossRootMixed](../../../../lean/LogicUnity/CrossRepo/RoadCrossRootMixed.lean). Namespace `LogicUnity.CrossRepo.RoadCrossRoot`. All statements below assume `g : Jumps T F` unless marked otherwise.

## The target as a signature

- Input: a raw tape `P : Pat` and a fuel `ℕ`. Output: `Option (ℕ × ℕ)`, monotone in the fuel.
- Names: `family`, `accepts`, `ltName`, `denotes`, with `domain`, `comparison`, `spectrum`. These are `Cross.lean`'s, restated in a module without change, so they are usable as the output type as they stand.
- Promise: `Valid P`, `HasRankRaw P a`, `a < height F`. First deliverable: the promise restricted to `InLanguage T P`.
- Wanted: `tr fuel P = some i → accepts T i ∧ denotes T i a` on every input, and `∃ fuel i, tr fuel P = some i` under the promise.

## Proved [Lean]

1. **Prefixes are literally named.** `prefix_named`: in a valid stable deletion-free ranked tape `N`, every proper prefix `U` of length ≥ 2 is the child of a successor call at some address (`childAt N xs = some U`). `frozen`: a prefix `B` of a root stays a prefix of every cone node until the walk passes through `B` itself.
2. **A translation that takes the tape alone.** `literal T fuel P` searches the pairs for one whose successor call has child `P`.
   - `literal_sound`: any output is accepted and denotes the rank of `P`; `P` is then valid, stable and of rank below `height F`. No hypothesis on `P`.
   - `literal_halts_iff`: it halts exactly when `P` is the child of some accepted name. `literal_complete`: this includes every proper prefix of length ≥ 2 of every node in the cone of every `family T n`. `literal_mono`, `literal_compare` (two such inputs are compared by `ltName` alone).
3. **Mixed inputs.** `mixedName T fuel P` parses `P` with `decode (T 5)` and searches for an accepted name whose child is a recognized Mixed tape of equal rank (`Mixed.exactEq`).
   - `mixed_sound`: any output is accepted and denotes `u.rank F` for the recovered source `u`.
   - `seed_translated`: the seed tape gets an accepted name denoting `coreBound`.
   - `spine`: the rows of a Mixed source are `factorRows`, or properly extend `wRows T m` (position C, unit coefficient, over the seed, at the m-th base) for some m. No legality needed.
   - **`absent`: the tape of a legal Mixed source other than the seed tape is not a prefix of any node in the cone of any `family T n`.** Hence `not_named`, `literal_diverges`.
   - **`mixed_halts_iff`: `mixedName` halts on `P` iff `P = stem ++ factorRows`.** `mixed_diverges`: it returns `none` at every fuel on every legal source of rank ≠ C.
   - `outside`: if an accepted name has a child of rank ≠ C, that child is not in the Mixed language.
4. **Exact form of what is missing.** `byOracle_sound`, `byOracle_halts`: a three-way test of the input's rank against the ordinal of each accepted name gives the translation by search, halting whenever the rank is below `height F`. `cmpName_spec`: a translation gives that test back. So translating a class of inputs is the same as deciding their ranks against chain names.
5. **Where the Mixed ranks are.** `free_base`: for blocks `V`, `W` of ranks a, b and any block `U` of epsilon rank z with a ≤ z < next(level a F b, a), the tape `U ++ inscribe (atBlock V) W T (slot U)` has rank next(level a F b, a). `move_rank`, `mixed_free_base`: that is the rank of `move p q d kids []`. `seed_free_base`: the rank of `move seed q d kids []` is carried by a block over `bRows T 0`, which is `family T 0` minus its last row.

The proof of `absent` uses no row inspection. A walk from `family T n` keeps the prefix `stem ++ bRows T m` (m ≤ n) until it reaches that tape, whose rank equals that of `stem ++ wRows T m` (`bBlock`, `wBlock`); a Mixed tape properly extends `wRows T m`, so its rank is strictly larger (`prefix_gap`), and the two prefixes have different lengths. For m > n the root itself is a proper prefix of the Mixed tape.

Executability: `literal`, `mixedName`, `byOracle`, `search`, `childAt` are plain `def`s, compiled by Lean, and `#eval` runs `literal` and `mixedName` (on the empty tape, result `none`). `#print axioms` on them lists `Classical.choice`; it enters through proofs inside the imported definitions, since Lean rejects noncomputable content in a compiled `def`. I did not trace which proof.

## Not proved

- **The translation on recognized Mixed inputs of rank above C.** Not started beyond the obstruction.
- Any extension to a wider class other than the cone-prefix class of item 2.
- Any non-computability reduction.

## Exact residual

By item 4 the missing object is a computable `c : Mixed → ℕ × ℕ → Ordering` with

> `∀ u, u.legal → ∀ i b, denotes T i b → (c u i).Compares b (u.rank F)`.

By `outside` it cannot be an intra-Mixed comparison: above C every named tape is outside the language, so `Mixed.cmp` and the parser do not apply to it. By item 5 the tapes that do carry Mixed ranks have the Mixed segment over a base block different from the position block. A rank calculus is therefore needed for the tapes `U ++ inscribe (atBlock V) W T (slot U)` with `U`, `V`, `W` ranging over cone nodes, including the test a ≤ z < next(level a F b, a).

[hand] In the cone of `family T 0` the bases that occur are the chain's own iterates, with unit coefficient (`firstLevel`), and I expect positions of non-epsilon rank on the way down. Neither is covered by `Mixed.cmp`, whose terms have coefficient ≥ C and epsilon positions. Not checked: whether the tape of `seed_free_base` with `q = seed` is the child of an accepted name in root 0.

## Scope

The rank-a lane reports (modules `RoadRankADiagonal`, `RoadRankAChain`; I read `attained`, `peak_outside`, `diag_jumps` in the source and did not build them) a valid stable tape of rank exactly `height F` outside the Mixed language, and a diagonal row giving a new supported base. So "valid of rank below H" is a genuine restriction on the input, and tapes built with diagonal rows need names of their own. They are outside this lane.

## Checks

`lake build LogicUnity.CrossRepo.RoadCrossRootMixed` (which builds `RoadCrossRootLiteral`): Build completed successfully (5816 jobs), no error and no warning in either module. `#print axioms` on 29 theorems: `propext`, `Classical.choice`, `Quot.sound` only (`spine`: `propext`, `Quot.sound`). No `sorry`, no `native_decide`. Trimmed log: [build.log](build.log); full log and scratch files in `archive/`.
