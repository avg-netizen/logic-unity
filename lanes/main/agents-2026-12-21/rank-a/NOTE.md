# RANK (a) — H is the rank of a valid stable tape, so R ≠ H; one limit row is the next constructor

21 December 2026 · Claude lane rank-a (Fable 5.2) · [Lean] Candidate A · Components 4, 6, 8 · Roadmap Active 2, test (a)

**Decision.** The second alternative holds. For every supported base (`Jumps T F`, in particular the epsilon base) a valid stable ranked tape has rank **exactly H**, no tape of the Mixed language has rank H, and

> H + ε₀ ≤ U ≤ R.

No display, measure or rank-existence hypothesis is used. Mixed is not cofinal in the calculus.

**The tape (epsilon base, 17 rows).** The sixteen rows of rank H₀ (`large_tape`, A-R2008) and one more row:

`(0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,4,5,6,7)/2 (5,6,7,8)/1 (0,1,2,6,8,9)/3 (3,4,9,10)/1 (0,1,2,9,10,11)/3 (3,4,9,11,12)/2 (0,1,2,9,12,13)/3 (3,4,9,11,13,14)/3 (0,1,2,9,14,15)/3 (3,4,9,13,15,16)/3 (0,1,2,9,16,17)/3` **`(0,1,2,11,17,18)/3`**

**Why.** The witnesses of the Hₙ (`Cross.lean`, `family`) are a literal prefix chain, and each base change appends the same six rows `tail j q` shifted by 6 (`large_tail`, `tail_lift`). Rows 11–16 above are that tail. The last row is a limit row with parent 11, so its m-th expansion copies rows 11… m times with doubling and is literally the witness of H_(2^m − 1). `Check.lean` confirms this on the raw operations for m = 1, 2, 3; the proof goes through `Block.close`.

## Proved

[RoadRankADiagonal](../../../../lean/LogicUnity/CrossRepo/RoadRankADiagonal.lean)

- `TailOp`, `TailOp.Sound`: a base change that only appends rows after the block (`rows j q`), repeats by the Qi shift (`again`), preserves `Jumps`, and whose function has values fixed by the old function.
- `TailOp.Sound.diag`: **the diagonal of a sound tail change is a sound tail change.** Rows: the appended rows and one limit row whose parent is the first appended row. Function: `derivFamily` of the finite iterates, i.e. the enumeration of their common fixed points. `Sound.next_diag`: its first value above z is sup over n of the first values of the iterates.
- `large_sound`: `largeRows` with `largeOn` is a sound tail change. `diag_jumps`: `Jumps T F → Jumps (diagRows T) (diagOn F)`.
- `height_eq`: **H = the first value above C of `diagOn F`**, the enumeration of the common fixed points of all Fₙ.
- `peak_block`, `peak_valid`, `peak_stable`, `peak_rank`: the tape `peak T` is a valid stable linked block of rank `height F`. `peak_rows`: the 17 rows above. `epsilon_peak`: the epsilon instance.
- `language_below`, `peak_outside`, `attained`: every tape in `InLanguage T` has rank < H; `peak T` is not in the language.
- `stable_room`, `below_stable`, `below_all`, `all_room`: `height F + ε₀ ≤ stableSup ≤ allRankSup`.
- `beyond`: `height F < height (diagOn F) ≤ stableSup`. The whole Mixed language over the base `diagOn F` is supported, so every A-R2254–2306 theorem stated for `Jumps` applies to it.
- `tower_sound`, `tower_block`: every finite iterate of the diagonal is sound and realised over the seed block (k limit rows with parent 11 at the epsilon base).

[RoadRankAChain](../../../../lean/LogicUnity/CrossRepo/RoadRankAChain.lean)

- `family_next`: for normal Gₙ with Gₙ fixing the range of Gₙ₊₁, the first common fixed point above z is supₙ of the first values above z.
- `TailOp.Chain.limit_sound`: **the limit of a copy chain of sound tail changes is a sound tail change** (rows: head, one unit, one limit row with parent the first unit row).
- `tower_chain`, `second_sound`, `second_block`, `second_rows`: the finite diagonals form such a chain. The 18-row tape ending `(0,1,2,11,17,18)/3 (0,1,2,17,18,19)/3` is a valid stable block of rank supₖ of the first values of the k-fold diagonals.

Build: `lake build LogicUnity.CrossRepo.RoadRankADiagonal LogicUnity.CrossRepo.RoadRankAChain` passes (5815 jobs, `build.log`). Every `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (`peak_rows`: none). No `sorry`, no `native_decide`.

## Not proved

- No upper bound for R, and no identification of R. R = U against R = U + ε₀ (A-R2047) is untouched.
- Strict increase along `tower` and at `second` is not proved (only `beyond` for the first step). Not needed for the decision.
- H is not claimed to be the first rank missed by Mixed; C + 1 already is (`Boundary.lean`).

## Residual

The roadmap claim "R = H" is refuted and has no replacement here. What the two closure theorems show is that the height of a language generated from `large` by finitely many named operations is not a candidate either, whenever its witnesses form a copy chain.

[conj] The limit rows appended after the tail form an ordered forest under the first tail row (`tower k` is k leaves, `second` is a path of length two). For every forest x the rows `tail j q ++ pat x` are a sound tail change whose function is the x.o-th iterate of the diagonal on `largeOn`, with x.o < ε₀ as in `raw_theorem_O`. The missing statement is the simultaneous recursion: a definition of the α-th diagonal for α < ε₀ along the forest's own fundamental sequences, and `Sound` for it. `Sound.diag` is the successor step and `Chain.limit_sound` the limit step for chains of copies of one unit; a forest limit whose unit itself grows is not covered.

For the roadmap: CROSS-ROOT's promise "valid of rank < H" does not cover all valid tapes. A revised RANK (a) needs a new candidate for R; the row forms that carried ranks from C to H₀ (A-R1969–2008) can be put after the tail in the same way, acting on the base change instead of on the rank, and nothing here bounds that.
