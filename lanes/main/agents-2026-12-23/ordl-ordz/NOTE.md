# CROSS-ROOT: the class of the budget-free reader is the old class: `OrdL = OrdZ`

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0105-claude-opus56-ordl-ordz`.
Module `RoadCrossRootLeafSame`. **CROSS-ROOT itself stays open.**

## 1. The answer [Lean]

Yes, with equal rows and steps, not only up to an equivalence, and with no hypothesis on the tape.

- **`ordL_iff : OrdL P ↔ OrdZ P`.**
- `expo_iff`: for every `U`, the exponent reader with leaves `pathLeaf epsStep (rowsFuel |U|)` and depth `|U|+1` returns
  on `U` iff `∃ x, Assembled U x`. **`decAssembled : Decidable (∃ x, Assembled U x)`**, also for tapes without a rank.
- `leafF_iff`: `leafF P` returns iff `Valid P ∧ Clear P`, or `P = stem ++ U` with `TreeBase U` or `∃ x, Assembled U x`.
- `ordZ_iff : (∃ n k, (ordZ n k P).isSome) ↔ OrdZ P`: the old reader with budgets has the same class too.

So for `OrdZ`, without budgets:
- **`decRankedZ : Valid P → Ranked P → Decidable (OrdZ P)`**; `decOrdZ` for every `P` with `Ends P`.
- `cmpZL P Q (p : OrdZ P) (q : OrdZ Q) : Ordering`, `cmpZL_spec`: both ranks exist and it is their order.
  `cmpF_classZ`: on tapes where the search ends, `cmpF` answers iff both lie in `OrdZ`.
- `OrdZ.joint : OrdZ P → JointInput WideZ P`. `OrdZ.name`: for `P` in `OrdZ` with `Target P x`, `nameL` gives a name of `x`.

**Which class to keep.** There is one class; `OrdZ` can stay the name in statements, and `OrdL` is the form used for proofs about
the reader. `JointInput WideZ` contains `OrdZ`; it also has the clauses `mixed`, `path` and the covered limits. Whether it is larger was
not examined. Decision and comparison are proved for `OrdZ`, not for `JointInput WideZ`.

## 2. The proof

Each clause of `expo` is a rule of the block machine: product, power, self-power, next epsilon, index, chart without transient
calls. The index clause needs an index below `ω^ω`; the reader accepts only a natural exponent (`nat_val`).

The one point that was not clear is the leaf. `Assembled.path` needs a rank below `powerLimit = ε_{ω^ω}`, and `pathLeaf` does not test this.
But `pathLeaf` returns only if the block of the first digit of the rank is read by `expo` *without leaves*. Such a block is assembled
(`none_assembled`), so its rank is below `powerLimit`, and its rank is the rank of the block that was read (`readName_low`,
`path_assembled`).

## 3. What is not covered

- Tapes without a rank: the search may not end on them, so `OrdZ` is not shown decidable on all tapes.
- A bound for the depth computed from the tape (see `../transient-chains/NOTE.md`); a useful running time.
- The eight four-row tapes whose chains did not end in the runs there were not touched.

## 4. Checks

Build of `RoadCrossRootLeafSame`: 6266 jobs, EXIT 0. Axiom audit (`scratch/LeafAudit.lean`): 24 of 24 only propext, Classical.choice, Quot.sound.
