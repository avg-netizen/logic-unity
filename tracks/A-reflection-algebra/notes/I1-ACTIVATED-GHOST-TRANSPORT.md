# Activated spacers: exact transport criterion and one-way rank bound

This extends the [raw spacer transport](I1-RAW-SPACER-TRANSPORT.md)
after a head-zero copy. It is a paper proof with a literal Python
control, not a new Lean result. It concerns original raw moves,
including multi-pin copying and completion, not a pure-word lift.

## 1. Track the extra triangles instead of erasing them

Retain the spacing (f) on native owners and the same mapped
bodies. At the unoccupied addresses (j), now permit triangular
rows ([y,j,j+1]/1) with (y<j) and (y) in the image of a
native address under (f). Call them **extra triangles**. Their
heads can be positive. They are never suitable for completion.
Matched predecessor edges still commute and the starting points of
all matched completion chains are in the image. Hence the padded
tape is complete exactly when the native tape is complete, using
the actual gap tests, also for arbitrary right extensions.

For a matched opening with cuts (a,b) and native owner (n), its
ordinary write has the same updated map
~~~text
g(n+k) = f(n) + f(a+k) - f(a)      for 0 ≤ k ≤ b−a
~~~
as for zero-head spacers. In the new donor interval every
extra triangle's owner and next address are in the affine copy
region (the successor at the upper endpoint is allowed). Thus
**the only additional possible failure is its head**.

More precisely, when the native copy succeeds, its tracked copy
fails if and only if some extra triangle in the padded donor
interval has head in
the half-open interval from the first padded terminal pin to f(a),
which is not a pin of the padded terminal. This is exactly the
missing-pin clause of apEntry. A head below the first pin is
fixed; a head at or above (f(a)) is in the affine region and
cannot exceed the donor's owner. When every such read succeeds,
the head of the copied triangle stays in the updated image:
entries below (a) are fixed or mapped to a matched terminal
pin, and entries in the donor region map according to (g).
The joint completion sweep then transports exactly as in the
zero-spacer theorem. Inserting matched completion faces merely
updates the address map and shifts all later triangles; it does
not turn an extra triangle into a suitable row.

In particular E's synthetic pointer has first pin equal to its
lower cut, so E has no additional gap in which a triangle can
block. The native successor and limit *classification* checks
use the single base donor and copy no extra triangles. When a
native ordinary copy fails, the tracked copy fails too:
a zero-cut guard still fails, or the same missing read is
encountered in a matched donor. Only the converse may fail.

### Earliest possible failure from freshly activated spacers

Start with only head-zero spacers. A head-zero M that succeeds
sends all the freshly copied spacers to the same old pinned
name (t_l). Every native row copied in that write has head
at least (t_l): zero is the least possible input and apEntry
is strictly increasing where defined. The completion faces
keep their heads, and (t_l) is strictly before the new owners
whose completions are being done. Consequently a native
terminal from that **same** materialization cannot be blocked
by an extra triangle newly activated in the write: its head
is above that extra head, or equal to it and hence pins it.

This is not a permanent invariant. A later write can copy a
native row with a smaller head from *before* the activated
triangle, placing the smaller head to its right. Old
triangles are not deleted by that write. The obstruction can
then appear as a missing pin in a later terminal's interval.

## 2. Conditional rank reflection now allows active extra rows

Suppose a valid complete native tape is related to a tracked tape
as above. At each literal native child propagate the tracker by
the rules just proved. Assume that at every reachable matched
native M, every extra head in its donor interval passes the
missing-pin test. Then **if the tracked tape is ranked, the native
tape is ranked and its numerical rank is no larger**.

Here one must not delete a trailing active extra triangle as
though it were an inert spacer. Instead, on the ranked target,
trim to the last matched owner using actual complete-prefix
reachability. This is legitimate because the matched tape
and its prefixes are complete. The padded child of the next
matched call is a true raw descendant, whose possibly active
trailing triangles can be treated the same way on the next
round. The initial and intermediate trims cannot increase the
numerical rank.

Induct on accessibility in the transitive closure of the raw call
relation of the ranked target. For each native child the trimmed
source's actual corresponding call gives a **strict** target
descendant, so the recursive use is licensed even when the
numerical rank of the target does not fall. For a native
successor the target successor adds one above the target child's
rank; for E take the supremum of the pointwise bounds on the
positive openings. M and deletion preserve value. The zero case
has native rank zero. This proves the one-way statement, not rank
equality: active extra triangles can add genuine work.

## 3. Actual blocking after two writes

The companion control starts with a valid length-10 native tape
and puts a single zero spacer at padded owner 4. The two actual
M's take their lengths from 10/11 to 12/14 to 14/16. The two
tapes remain matched, and the tapes returned by the first M
are complete. There is no intervening synthetic prefix cut or
drop of a trailing extra row. After the first write the
extra triangle at owner 13 has head 7. At the third terminal:

- The native tape still has an M.
- The padded tape's terminal is ([5,9,12,14,15,16,17]/3).
  The donor interval is ([12,14)).
- Native donor reads still match. The extra triangle at owner
  13 reads 7, in ([5,12)) and absent from the terminal pins:
  the padded copy is undefined, so its actual clause is deletion.

The mirror checks that this is the **only** undefined donor read.
The example is a control for failure of literal transport, not a
claim of numerical rank decrease or a counterexample to I-1.
It separates initial spacer activation from subsequent blocking,
and pins the missing obligation for any monotonic padding proof.

## 4. A persistent bound on reachable extra heads

Initially every zero spacer is bounded above by the head of its
nearest matched row on the left. This property propagates, even
after activation. A successful copy interval starts at a matched
owner. Hence any extra triangle in the copied interval carries
its nearest left matched owner into the same write. The two
heads are compared by the same increasing partial action and
their order is preserved. Right-to-left completion can replace
the matched row by several faces, but the last such face has the
same head up to the same increasing address change; it remains
the nearest matched row on the left. Prefix cuts cannot remove
that preceding matched row without removing the triangle.
Thus after every successful paired move and trimming, the extra
head is at most that of its left neighbor in the matched chart.

Consequently a propagated blocking head lies **strictly below**
its nearest matched left head in the donor interval. The
matched left head is a successful donor read, and equality would
make the extra read successful as well. In the actual obstruction
above these heads are 7 and 9 respectively. Dominance is necessary
for a propagated tracker but does not by itself prevent blocking.

There is a numerical warning about lifting this invariant. Take
the base, five native roots at owners 3 through 7, and the
terminal [3,5,8,9]/1. Its M adds three roots: the rank is 8.
Insert one extra triangle [4,6,7]/1 at owner 6, shifting later
rows. The extra read of 4 is between the terminal's head and
lower cut, unpinned; the terminal deletes instead. On the
resulting unary trace the extra triangle later adds only two
roots, giving rank 7. This example starts with an **arbitrary
positive extra head against a preceding head of zero**. It is
not reachable as a propagated tracker from ordinary zero
spacers by the rules above. It refutes unconditional monotonicity
for arbitrary extra triangles, but not for genuinely propagated
ones. The executable audit verifies both unary ranks and the
failure of left-neighbor dominance in this second control.

## 5. An unconditional reflection theorem for shared left reads

A stronger condition *is* closed and eliminates all false blocking.
Require the head of every extra triangle to be an actual entry,
other than the final next-address entry, of its nearest preceding
matched row. This condition is about equality of the selected
address, not just the inequality proved in section 4.

Whenever a donor interval contains the triangle it also contains
that preceding matched row: the interval starts at a matched owner,
and the preceding matched row is between that start and the
triangle. The native copy already has to read the shared address
successfully in the preceding row. So the extra triangle cannot
introduce a missing-pin failure. Both occurrences are mapped by
the same actual entry function, preserving the witness. No
assumption about whether the active terminal has head zero is used.

The witness survives the sweep too. The last completion face of
the preceding matched row keeps all its old entries except its
old next-address entry, and stays the nearest matched row on the
left. Its subsequent shifts apply to both occurrences of the
witness. Without a completion that row is unchanged except for
the same global relabeling. Cutting a right suffix cannot remove
the preceding matched row while retaining its associated triangle.
Thus the condition is preserved by every propagated literal
call and by the trims used in the rank-reflection proof.

**Unconditional consequence.** For any valid complete native tape,
insert arbitrary zero spacers only after native rows whose head
is zero. Then *if the resulting spaced tape is ranked, so is the
native tape, with rank no greater*. More generally the same
conclusion permits an arbitrary initial extra head selected from
the preceding native row's entries other than its final next
address, transported to the spaced chart. This is a sufficient
syntactic condition on the **initial** tape and spacing, not a
hypothesis about all its future copy traces. Indeed every initial
extra head is zero and shares the preceding row's first entry.
The propagated extra triangles can acquire positive heads and can
cross later donor intervals; the invariant still supplies their
reads. The higher rank 2→4 example from the first spacer note
already satisfies the initial condition, so reflection here does
not imply numerical rank equality in the other direction.

Mere left-neighbor inequality is not enough, even for numerical
rank reflection on an arbitrary tracker satisfying it. For
example, take the base, native roots at owners 3, 4, 5, 7, 8,
the triangle [5,6,7]/1 at owner 6, and the terminal [3,5,9,10]/1
at owner 9. Insert [4,7,8]/1 as an extra immediately after the
native owner 6, re-spacing the later native rows. The extra's
head 4 is below the preceding head 5 but is not a read of that
row. It blocks the terminal M, and the two unary traces give
native rank 10 and tracked rank 9. This is an arbitrary
initialized extra, not a counterexample to the shared-read
theorem or a claim that this tracker is reachable from zero
spacers.

The companion audit tests the shared-read invariant through
more than twenty thousand actual matched calls including
head-zero writes crossing ghosts, limit openings, and states
with active extra triangles. These are source-faithful executable
checks of the paper transport, not Lean verification.

## 6. Shared-read gaps can amplify the rank exponentially

The one-way inequality is sharp even with the new invariant.
On the rank-2 unary tape in the spacer note, put k successive
spacers after owner 3. All share its literal zero. The exact
padded rank is **2^(k+1)**, so no finite additive correction
uniform in the gap widths can restore equality.

Here is a reusable doubling calculation. Over a stable ranked
prefix H, let B be a nonempty block of zero triangles and native
successors, starting at owner a ≥ 3, with r native successors.
Append k pointer triangles, each pointing to a. The rank is
rank(H) + r·2^k, with ordinary ordinal addition on the left.

For k=0, B peels off by its deletion/successor clauses. For k+1,
the last triangle performs an affine M. It is replaced by an
ordinary copy of B and the preceding k pointer triangles.
The copied pointers are rebased to the first owner of the
copied B. Completion is trivial: H is stable and its gap
tests are unchanged, the triangles are unsuitable, and the
native successor gaps stop at the base. The earlier block
with k pointers has rank rank(H) + r·2^k by induction. The new
attached block with k rebased pointers contributes another
r·2^k by the same induction over that stable ranked prefix.
The M itself does not add to the rank.

In the displayed k-spacer tape the first head-zero M copies
the interval from owner 3 through the k spacers inclusive,
right before the native successor. Its copy map sends zero
to owner 3. Hence its child is the doubling calculation with
H the two base rows, B the k+1 zero triangles followed by one
native successor and one zero triangle, and k+1 appended
pointers to owner 3. Here r=1 and rank(H)=0. The tests verify
the unary widths and ranks for k from 0 through 9.

## 7. Sharpness against arbitrary future terminal tests

For a positive extra head, sharing the previous row's read is
not just a convenient sufficient rule. If it is unshared, some
valid extension exposes it as the sole cause of a missing pin
in its two physical donor rows (the native donor and that
extra). Thus no invariant based only on the two current rows
can declare every positive unshared read harmless against all
future raw terminals.

Let the nearest preceding native owner be i, and let the extra
head be the image of h, with 0 < h < i. Assume the native row
at i does not read h. Let A be the increasing list consisting
of 0 and all the distinct body addresses of that native row,
so h is not in A. Put l = |A| + 2. In a later slot n, choose the
terminal of step l with entries

~~~text
A ++ [i,i+1] ++ [n+2−l, ..., n+1].
~~~

Choose n large enough that the final list starts after i+1;
insert neutral zero triangles in intermediate added slots.
The terminal has length 2l, lower cut i, upper cut i+1,
first pin 0, and correct owner/next. It is not a native
canonical limit: when l=3 its prefix starts with 0,i,i+1
with i≥3, and for larger l the width is not six.
The native donor's old reads all occur in A, so its copy
succeeds. In the spaced interval between f(i) and f(i+1),
the extra read f(h) is below the lower cut and above zero,
but is not among the mapped pins. Thus the tracked copy
fails. If the original tapes were complete, these added rows
remain complete, since the new terminal is even.

The executable audit instantiates this construction over
finite valid donor bodies with one extra. The argument is
uniform in the donor's width and the size of the old chart.
It asserts an admissible **extension**, not that every such
terminal is reachable from the original seed.
