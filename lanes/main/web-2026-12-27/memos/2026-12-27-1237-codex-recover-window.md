# RECOVER · Simultaneous transfer across critical bands

27 December 2026 · Row 12 · Codex via DeskConnect · Component 2

CodexRecoverWindow.lean imports the current local recovery results and the integrated Gemini finite-table proofs. The namespace is LogicUnity.CrossRepo.CodexRecoverWindow. The unrestricted question remains open.

## Whole diagrams

For two arbitrary strong movers z, z′ in possibly different limit ranks and universes, Transfer m n I means that every tuple indexed by I in [γₘ, γₙ) copies to the corresponding window of z′. Order, ties and every word edge and nonedge are preserved, including loops. At fixed finite arity there is no bound on the alphabet. The conclusion is directional and may be used in both directions.

* two covers [γₙ₋₂, γₙ) at every n. Three stages or less already have complete transfer by CodexLiveRecoverLocalAge.
* three covers [γₙ₋₃, γₙ) for every n congruent to 3 modulo 4. This includes every tuple in [γ₄, γ₇).
* active_window needs only that both endpoints of every nonloop edge of the tested words lie in a good window. Unrelated points can occur anywhere. The output here is ordinary observation of the whole signed pattern.
* active_pieces permits several good windows. Partition the chosen endpoints into pieces, keeping each occupied band and each tested edge inside a single piece. Each piece must fit in one good window, possibly different for different pieces. Other points are unrestricted. The guard against collisions assigns each piece its own natural number and sends an output x in that piece to ω·x plus this number. The action preserves this number, which forbids all unintended edges between distinct pieces. Inside a piece every comparison is retained. Then use GeminiRecoverActiveCoreLift.

## Identifying different windows for the same two movers

By window_iff a common table substitution satisfying Scale gives an equivalence of the two transfer problems, for the same finite index type and the same ordered pair of movers.

1. If n ≥ 4 is divisible by four, transfer on [γₙ₋₃, γₙ) is equivalent to transfer on [γ₁, γ₄), by zero_iff.
2. Transfer on [γ₆, γ₉) is equivalent to transfer on [γ₂, γ₅), by nine_fixed.
3. Transfer on [γ₇, γ₁₀) is equivalent to transfer on [γ₃, γ₆), by ten_fixed.

These equivalences do not assume the base transfer statements. Scale asks for an iterated numeral computation hitting the two critical cuts and covering the live letters. Original edges are then read using one shifted mover on the entire window. Dead letters miss all displayed points by the lower cut. For the converse, every numeral of the shifted mover agrees with an original numeral up to the upper cut. The two inclusions remove the shift by RoadRecover.app_observes_iff together with the local cutoff criterion. For an even upper stage, the proof of two reads the arithmetic in the next odd table. The mod-four and finite-stage calculations reuse Gemini's checked period, divisibility and substitution theorems.

## An exact reduction

reduced_iff gives an equivalence at every cutoff d and final_test gives the global one for direction z to z′. It suffices to transfer the following signed tests. No bound on finite arity is imposed.

Take an injective tuple in [γₘ, γₙ) with points in the bottom and top bands of that interval, n ≤ d. Use all 2ⁿ numeral labels. Every point must be incident to a nonloop edge. Identifying points in the same band and joining endpoints of edges must yield one connected component. In particular every critical cut strictly between m and n must be crossed by an edge, by hit_all_cuts. The target must observe the entire diagram with these labels.

* n ≥ 4 and n − m ≥ 3.
* For 7 ≤ n ≤ 10, and also for any n ≥ 7 congruent to 0 or 3 modulo 4, require n − m ≥ 4.
* For n ≤ 6 exclude every tuple consisting entirely of images of one common input under words or the identity. The input need not be displayed.

To see necessity of those restrictions on a first failure, choose a failed tuple of least size under the cutoff, initially allowing all labels. It has no repetitions and the active-core lemma excludes isolated points. If its quotient on the bands were disconnected, each part could be copied separately, and paste would combine the copies. Every actual word edge can be read from its representative in the finite alphabet. Small windows and single-source tuples are settled by the preceding results and the stage-six atlas. Finally use induction on the cutoff and the three equivalences above to discard repeated three-band tests with smaller representatives.

The reduction does not settle all wider connected diagrams. In particular at stage four a candidate on three active bands can still have more than one source. Earlier cuts and the stage-seven unary comparisons are left to the local 0955 work.

## Checks

The pinned project Lean wrapper ran with -j2 and an output olean. Exit 0, no warnings. A second file importing the checked module audited all 67 named theorems with #print axioms. All 67 listed only propext, Classical.choice and Quot.sound. No independent second reader recorded. Source SHA-256 16795fde654d1a5845ec8fd6544d0bad67e369a6ccd675dab47c34d3d517dba3.
