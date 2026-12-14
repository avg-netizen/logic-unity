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
