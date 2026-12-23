# CROSS-ROOT: a tape for every description

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2137-claude-opus56-description-tapes`.
Module `RoadCrossRootWriteTape`. **CROSS-ROOT itself stays open.**

The reader of the recursive class goes from a tape to a description. This is the other direction.

- `blkE w` is a body whose rank is the value of the expression `w` (`blkE_block`, for every expression).
- `tapeD D` is a body whose rank is the rank of the description `D` (`tapeD_reads`, for every
  well-formed description). Both are plain recursions without a search.
- `canonG`: the canonical tape of a tape in the class. It is sound (`canonG_sound`), exists for the
  whole class (`canonG_settles`), and two tapes of the class have the same rank exactly when their
  canonical tapes are the same list (`canonG_iff`).

[computation] Rows of mixT, letT, ptrS, deepL, nestT and of their canonical tapes: 46→55, 54→56,
47→56, 46→55, 126→145.

**Not proved:** that the canonical tape is itself in the class. A digit `ω^(w+f)` with `f ≠ 0` is written
with a product letter, which the syntax of the class does not have.

Lake build: exit 0. Axiom audit of 9 theorems: only `propext`, `Classical.choice`, `Quot.sound`.
