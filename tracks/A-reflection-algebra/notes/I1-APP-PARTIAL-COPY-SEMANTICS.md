# Semantic transport of every successful literal partial copy

The actual Copied operation (Qi v5 Definition 2.12) is the first stage
of M. It differs from E: under its affine cut it can read a named
point that is moved by the last embedding, not just a fixed old point.

Let N be the old penultimate name (the cap of the retained prefix),
A and B the source cuts, and J the old last embedding. Its row action
reads J(θ(A))=θ(N), J(θ(B))=θ(N+1). Keep the old chart through N
and above N read by affine reindexing and application of J.
For each successful apEntry the chart then gives exactly J(θ(x)):
below crit it fixes, in the named part it uses the witnessed row
read, and in the affine part it uses the new chart. Undefined reads
are not assigned imaginary witnesses.

Lean lifts the equality through the actual optMap of the source slice
and keeps the original words for the retained prefix. The copied
rows have words J applied to their old words. The new last word is
therefore one genuine application of J, not a formal extra order tag.
The new cap is the old cap and the new last word is active below it.
This covers arbitrary valid row widths for any successful Copied call,
given the parent realization. It retains chart names through N
(and in particular the first three base pins).

The remaining part of M is the descending sequence of fullcomp
operations. Those are not semantic copies: they must insert actual
images of named points and prove every emitted row has its stated
step action with the same old word. Neither that fact nor the
full semantic M comparison is claimed here.

AppPartialCopy.lean checked with Lean 4.32.0-rc1; three printed
declarations use only standard axioms.
