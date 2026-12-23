# CROSS-ROOT: the depth of the joint reader is found by a halting search; comparison and decision without budgets

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0049-claude-opus56-transient-chains`.
Modules `RoadCrossRootLeaf{Ask,Halt,Chain,Long,Named}`. **CROSS-ROOT itself stays open.**

**Which kind of bound.** The rows of the images are bounded from the tape and the number of calls. The number
of calls is *not* bounded by a function computed from the tape: it is found by a search with a proof that it ends.

## 1. The search [Lean]

- `leafF P`: the leaf reader without a budget (`descT`, and the exponent reader at `rowsFuel`).
- `askF k P` has three answers: `some (some t)` (the term `t`), `some none` (no: every way was followed to its
  end), `none` (the depth `k` is not enough). A finished answer is the same at every greater depth (`askF_mono`).
- `OrdL`: the closure of the tapes read by `leafF` under isolated sums, ω-pointers and unary calls.
  `OrdZ.toL : OrdZ P → OrdL P`. The converse is not proved.
- `askF_sound`: a term that is read is the rank of `P`; no hypothesis on `P`.
- `askF_in`, `askF_ordL`: a yes is given only in `OrdL`, a no only outside.
- **`askF_halts : Valid P → Ranked P → Ends P`**, where `Ends P := ∃ k, (askF k P).isSome`. For both answers.

## 2. Comparison and decision [Lean]

- `readF P (h : Ends P) : Option Ot` runs `askF` at depths 1, 2, 4, …. **`readF_iff`**: it returns a term iff `OrdL P`.
- `cmpF P Q h k : Option Ordering`. **`cmpF_spec`**: an answer is the order of the ranks. **`cmpF_class`**: it answers
  iff `OrdL P ∧ OrdL Q`.
- `cmpL P Q (p : OrdL P) (q : OrdL Q) : Ordering`, total; **`cmpL_spec`**: both ranks exist and it is their order.
  With `OrdZ.toL` this covers all pairs of `OrdZ`.
- **`decRanked : Valid P → Ranked P → Decidable (OrdL P)`**, and `decOrdL` for every `P` with `Ends P`.
  `decAll : (∀ P, Valid P → Ranked P) → DecidablePred OrdL`; the hypothesis is general I-1, which is open.
- `LeafNamed`: `nameL`, `nameL_spec` (names for `JointInput WideZ P` with `Target P x`) and `treeL`, `treeL_spec` (names on
  `TreeIn`), by search over the fuel of `nameZ`, `treeC`. These two are partial: no answer "no".

The definitions are executable; `h` is a proof and is not used in the run.

## 3. Chains [Lean]

- **`M_length_le`**: `Valid P → M P = some Q → |Q| ≤ growL |P|`, with `growL L = 2L(2L+1)`.
- `uch k P`: the image after `k` unary calls. **`uch_length`**: at most `growL^[k] |P|` rows.
- `uch_ends`: on a valid ranked tape the chain ends. `chain_images`: with `moves P h` the number found by search,
  every image on the chain has at most `growL^[moves P h] |P|` rows.
- **`uniform_moves`**: for each `L` some `B` bounds the calls of all valid ranked tapes with at most `L` rows. It exists
  because these tapes are finitely many; nothing is computed.
- `OrdZ.chain`, `OrdL.chain`: a valid tape whose chain meets the class lies in the class.

## 4. Examples

Kernel checked (`LeafLong`):
- `(0,1,2)(0,1,2,3)(2,3,4)`: 19 calls to the empty tape. `(0,1,2)(0,1,2,3)(1,3,4)(1,2,4,5)`: 376 calls. Both lie in `OrdZ`.
  So such a `B` is at least 20 for `L = 3` (`moves_three`) and at least 377 for `L = 4` (`moves_four`).
- `n4_out`: `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3` is valid, the search ends with no, and it is outside `OrdL`.
  Whether it is ranked was not looked at.

[computation], Python port of `RawBLP` (`scratch/bp.py`; it agrees with the kernel on 19 and 376), all 112 valid tapes with four rows:
95 chains reach the empty tape, the longest after 6570 calls (at most 55 rows), so these tapes lie in `OrdZ`; 9 end at
a limit; 8 did not end. Four of those 8 were run for 14 s each: after 3570 to 5071 calls the images had 37,000 to 54,000
rows. Whether these 8 end, are ranked, or lie in `OrdZ` is not known.

[computation], interpreter: 4 ms for the three-row tape, 0.6 s for the four-row tape with 376 calls, `cmpL` on the pair 0.8 s,
`mixT` 0.3 s. A run of `askF 16` over all 112 four-row tapes did not finish in 60 s.

## 5. What is not covered

- **No bound for the depth computed from the tape**, and no proof that there is none. The numbers above (19 at three rows,
  6570 and more at four) speak against a small one; they are no proof.
- **Tapes without a rank.** Without `Ranked P` the search may not end, so `OrdL` and `OrdZ` are not shown decidable on all tapes.
- `OrdL ⊆ OrdZ`: open point is whether every block read by `expo` is `Assembled`. For `OrdZ` itself the search gives: never no
  on a member; a yes only shows `OrdL`.
- A useful running time: each depth reads every image again, and `leafF` is slow on long tapes.

## 6. Checks

Builds of `RoadCrossRootLeafLong` (6263 jobs) and `RoadCrossRootLeafNamed` (6265 jobs), EXIT 0. Axiom audit
(`scratch/LeafAudit.lean`): 43 of 43 only propext, Classical.choice, Quot.sound.
