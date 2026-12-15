# Double copying: literal ω² and two compatible local chart changes

Candidate A, components 4 and 12. This extends the literal first-limit
chart test, not the definition of Carlson's programme.

Append the literal row (0,1,2,3,5,6)/3 (`double_literal`) to the first limit. Its positive
Qi calls copy the **two-row** block made from one root and its own limit
gate. Write band(k) for k copies, and spill(k,n) for k complete blocks
followed by n roots. The Lean equalities certify the actual evaluator:

* doubleLimit calls band(2^(m+1));
* band(k+1) calls spill(k,2^(m+1)), copying the final block's root;
* spill(k,n+1) deletes its final root and calls spill(k,n).

By induction using those equalities, band(k) has rank ω·k,
spill(k,n) has rank ω·k+n, and the double limit has rank ω².
No branching enumeration or placement by precomputed ranks is used.

The charts read the **raw occurrence names**. In the two-row bands,
names 3+2k and 4+2k map to ω·k+3 and ω·k+4. The actual shift of a moved
name by 2k is ordinal translation on the left by ω·k; the old names
below 3 are fixed. At the inner gate the spill chart retains the band
chart through its first root's last pin, 4+2k, then allocates finite
room in the ω·k block. At the outer gate the parent chart retains
the band chart through pin 5, and uses ω² at its new endpoint. All
charts are strictly increasing and their actual last cards descend
on all three kinds of calls.

This is formal order transport on genuine copy geometry, not a
construction of elementary embeddings or any same-last-cardinal
application guard. Next test: replace the dyadic block geometry by
an arbitrary movable suffix and characterize when overlapping
charts can be glued while retaining true action witnesses. A
particular obstruction to lift must be separated from mere
last-cardinal order. The full bridge to Laver's F remains open.

Lean 4.32.0-rc1 verified AppDoubleCopy.lean and eleven printed
declarations using only standard axioms.
