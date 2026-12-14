# Advance completion can raise or lower the literal raw rank

The complete-component reduction is about existence of a rank. It is
not a numerical-rank invariance or monotonicity theorem for
normalization. Both directions fail on literal valid tapes in Lean,
without assuming general I-1 or using an M-choice cutoff.

## A loss across an actual limit

Use the common prefix in `RawCompletionRankShift.prefixTape` and
append the high suitable row [3,4,9,10,11]/2. Its incomplete M scans
rows 4 through 8, including a pointer that reads 5. The copy yields
three roots, a limit pointer to the second of them, and one more root.
With γ the rank of the common prefix, the pointer's actual E children
have ranks γ+1+2·2^(m+1) for m≥0: only its two roots are repeated.
Thus the original tape has rank **γ+ω+1**.

Completing in advance inserts source name 6 and two final faces. The
completed odd face now scans rows 6 through 8, and 5 is below its
lower cut without being pinned. Copy fails and it deletes. The earlier
even face copies just roots 4 and 5. The completed normal form has
rank **γ+2**. In particular, the original M child is not a literal
descendant of this normal form, since that would increase rank along
raw calls.

## A gain

In the second fixture, the original suitable [3,5,9,10,11]/2 fails
because its earlier scan reads unpinned 4. Its completed even face
still fails. The completed odd face instead copies a later span
containing two passive roots and gains two successors. If γ is the
rank of this fixture's shared prefix, the original rank is **γ**
and the normal form's rank is **γ+2**.

## A successful M that actually inserts two high rows

`doubleSeed` exposes a different issue from advancing completion:
its actual Copy result has 11 rows and its actual M result has 13,
so two high insertions happen in the literal call. The resulting odd
face deletes, while its even face copies two roots. The previous
completed block is retained. The checked rank of the seed is
`((γ+2)+1)+1`, over the first fixture's prefix.

The normal forms above are the actual decreasing completion sweeps,
and Lean checks stability. The obstruction is numerical, not a
counterexample to I-1 or to the complete-component reduction. Any
M-aware comparison must allow changes in which archived names become
live; it cannot be an equality, a one-sided numerical inequality,
or a literal-descendant simulation in both cases.
