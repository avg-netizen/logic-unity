# G39: an independently ranked separated class, and its exact limit as a receiver

**Lean result.** Any valid Clean tape whose active requirements can
be covered by windows with pairwise disjoint complete pin intervals
is ranked. Width, step, excess size, number of windows, and spacing
between original names are unrestricted subject to ordinary Clean
validity. The class can mix arbitrary-width high-head excess with
other active windows. It generalizes the isolated rank-five probe:
the proof is one system construction, not a catalogue of selected
row shapes or bounded Python traces.

Use the lexicographic grid `ℕ ×ₗ ℕ` (order type omega squared)
and place name j at (j+1,0). Declare only the demanded active rows.
For a reflection test choose B larger than every second coordinate
present. Ordering on the finite test is then faithfully read by
the natural code u*B+v of a grid point (u,v).

1. Fix the points below the first caller pin.
2. Place the unpinned early points in the cell just before that
   first pin. Use second coordinates B+code(x), so the fixed test
   points in that cell still precede them.
3. For a point at or above the first destination pin, find its last
   preceding destination cell p_j. If q_j is the corresponding
   source cell, send (u,v) to (q_j, u*B+v−p_j*B).
   This hits every demanded pin. Comparisons within one corridor
   use the finite code; comparisons between corridors use strict
   order of their source cells.

An earlier active fact entirely below the caller top is fixed:
by separation, its whole hull is below the caller's first point.
The caller itself and later windows cannot be in the finite test.
Thus the proof supplies the exact `CleanRows.Sys.reflect`
contract, not just the pin transport part. The resulting grid is
well-ordered, and `ranked_of_separated_cert` applies the original
Clean theorem.

## The receiving class does not solve shared-read overlap

The exact Lean statement `separated_reflects_rename` says that if
an increasing renaming sends all original active windows into such
a separated family, those original windows were already separated.
Every old point and order relation survived. In particular,
ordinary shared-read padding cannot use this independently ranked
class to reduce a genuinely overlapping native demand. The broader
padding question may still have a different, stronger receiving
class; this gives a definite boundary for this one.

Neither theorem assumes canonical overlap nor decides its existence.
The next positive issue is whether a different noncanonical system
can handle a real shared active seam without making the minimum
earlier roof visible to its own reflector.
