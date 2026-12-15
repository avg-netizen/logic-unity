# Named-point movers and successor rebase

Candidate A / component 12. Lean now checks the action-algebra form
of Qi's named point movement lemma (v5 Lemma 2.11), using only the
given row action witnesses and embedding application, not ordinary
composition or a new supply axiom.

For every pair of names a<b in the actual chart of a valid tape,
there is an embedding with critical point θ(a) sending θ(a) to
θ(b). The first row supplies the first edge; its self-application
supplies the next. For any later adjacent output pair, the same
row gives an earlier ordered source pair; the constructed mover
between those two source pins is transported by applying the row
word. Concatenation of movers uses one application and fixing below
the later critical point.

Two concrete uses are checked. For deletion, the adjacent mover
takes a nonempty lining to the old final cap by changing only its
last witness, leaving the count unchanged. For successor iteration,
application of a named mover to the original first row gives the
synthetic first row at any later seam, keeping θ₀ and θ₁ and
changing only the image of θ₁. Neither changes the actual source
row behind the copied block.

Next prove the same word/last-cap boundaries on each of the 2^m
literal suffix chunks, then thread Qi's numerical successor trace
through them. The mover lemma does not assume that trace total.

AppNamedMove.lean checked with Lean 4.32.0-rc1; three printed
declarations use standard axioms only.
