# Unbounded actual high-row completions in one M call

`RawCompletionStripFamily.seed_ranked` is a ZFC theorem in Lean for
a native family with arbitrarily many genuine high completion rows
inserted by a single literal M call. It extends the two-insertion
fixture from [the rank-distortion check](I1-NORMALIZATION-RANK-DISTORTION.md).

For n≥0 the seed's Copy yields n+2 suitable high rows, each with
middle completion gap (4,9) and actually reading name 6. The native
descending M sweep inserts **exactly n+2** rows, replacing each
high row by an even and an odd face. It also shifts the entire
already-completed suffix after each insertion. The proof verifies the
real order of completion and the index shift, not an alternative
normalizing schedule.

On the completed strip, the odd face deletes because its copy tries
to read unpinned 5. The even face copies exactly two passive roots,
and then each of those roots adds one to the rank. This gives the
seed's exact numerical rank

    γ + 2(n+2),

where γ is the rank of the fixed context. The raw Copy, M, inserted
row count, validity, and every rank step are checked in Lean, with
no cutoff on n or simulation standing in for the raw operation.

The family's final caller is affine. Also, its post-completion
even faces use a fixed passive copy span. This is not closure under
an arbitrary moving M, does not handle cross-context archive reuse,
and leaves general I-1 open.
