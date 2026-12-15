# Semantic E transport for arbitrary supported literal suffixes

Candidate A, component 12. Lean now checks the general limit clause
of the semantic E comparison for each supplied positive finite input,
not just the first roots or the two-row nesting. The inputs are a valid
literal limit, its row-by-row action witnesses in an embedding algebra,
a strictly increasing ordinal-name chart (written on ℕ), and a base
lining of length m+1. There is no width, Clean, or support-shape
restriction beyond literal validity.

## Exact seam

Let N be the old last name and a the source suffix start. A transporting
word h has critical point θ(a) and sends θ(a) to θ(N). The chart ψ
keeps θ at every old name through N, and above N it reads the source
at j−(N−a) and applies h. Thus for every j, reading its actual raw
shift sh(a,N−a,j) in ψ equals applying h to θ(j). Below a this is
fixing below the critical point; at a the two endpoints agree; above
a it is the moved occurrence. All old words are retained and every
copied word is h applied to its original word. RowActs transports
the actual step length and all row pins, including mixed-width rows.

Raw copies satisfy the addition law for concatenating a shifted copy
of a whole prior suffix. This makes seam iteration agree with the real
dyadic evaluator on the entire suffix. The final word after a positive
number of copies has the form (J·l)·prev, while the final chart reads
exactly the original parent cap. Both app intermediates are active
below that cap; the base lining and its first three pins survive.

## Scope

This is the semantic limit clause of Qi's same-cap comparison
(Definitions 2.16–2.18 and Lemma 2.19), checked against the existing Raw
evaluator, not a new proof of the existence of all required
realizations. In particular it supplies neither a common ω-lining for
all children of one tape nor a general mixed-width M/completion action
realization. A fixed-cap observer still requires a separate argument.

Next: isolate the actual M/temporary-reflection read transport and
its guarding certificate, then join it to this E law. Do not replace
the remaining M witness by an ordinal chart. Lean 4.32.0-rc1 checked
AppMixedSuffix.lean; six printed declarations use standard axioms only.
