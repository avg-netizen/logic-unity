# Arbitrary spacer transport through literal raw copies and completions

**Proof on paper, with a source-faithful executable audit.** No new
Lean axiom check is claimed for this note. This is a transport inside
the full raw calculus, not a projection into pure pointers.

**Theorem.** Fix a valid tape (P) and an arbitrary spacing of its
addresses, keeping the base fixed and filling the gaps with the
three-entry rows ([0,j,j+1]/1). A literal positive-head M call
transports through this spacing, including its entire right-to-left
completion sweep. A literal E opening transports at its original
index. The new spacing need not be affine on any nontrivial
interval: each copy copies the old gap pattern. A head-zero M
transports if its donor interval contains no spacer.

Consequently, if every M in the literal call tree of (P) has
positive head, then (P) and its arbitrary spacing are ranked
together and have **exactly the same numerical rank**, when ranked.
More generally it suffices that no head-zero M copies a spacer at
any node, using the recursively propagated spacing. There is no
width restriction. These hypotheses are not proved for general
I-1. In fact omitting the head/interval restriction is false even
for rank equality: a concrete spacer changes the rank from 2 to 4.

## 1. Spacing with an end sentinel

Write (n) for the tape length. A spacing is a strictly increasing
map f: [0,n+1] → ℕ fixing 0, 1, and 2. A native row
((s,l)) at owner (i) has owner (f(i)). Its body (all entries
before the final two) is mapped by (f); its final entries are
(f(i),f(i)+1). All positions not of the form (f(i)) up to
(f(n+1)-1) receive spacers ([0,j,j+1]/1).
The last value is an end sentinel, not a row. It allows trailing
spacers, which delete without contributing to the rank. The first
two actual rows remain exactly the raw base, even when there is a
gap before the third.

Validity follows directly from owner/next, strict increase, and
unchanged row width and step; a spacer is also valid. The
predecessor of a matched owner is exactly the image of its old
predecessor, since the third-from-last entry belongs to the body.
In particular the predecessor chain starting at a mapped address
cannot enter a spacer as a nonimage point.

## 2. Copy the gaps, rather than assuming an affine chart

First trim trailing spacers so that the native terminal at (n)
is actually terminal. For a copyable terminal write (a,b) for
its two copy cuts and (n) for its owner. The original copied
owners are ([a,b)), and the padded copied owners are
([f(a),f(b))). The latter interval contains the image donors
and every spacer between them, including any spacer before the
upper boundary. (The terminal's two cuts are at or before its
owner, by validity and positivity of its step.) The spacing of
the resulting ordinary copy is
~~~text
g(x)   = f(x)                      for x < n
g(n+k) = f(n) + f(a+k) - f(a)       for 0 ≤ k ≤ b−a
~~~
This includes the end sentinel and is strictly increasing.
The new gap vector copies the donor gap vector exactly.

For an old body reference (x) below (a), the successful read
is either the untouched address (x) or the designated terminal
pin at step-offset; strict order and injectivity give the same
test after (f). That output is below the terminal owner.
A missing pin remains missing, and an above-cap input remains
above the cap. For a ≤ x ≤ b, the old result (n+x-a)
has image (f(n)+f(x)-f(a)) by the definition of (g), exactly
the new literal affine read. In both cases this applies to the
body; owner/next are handled by their row positions and do not
require (f(i+1)=f(i)+1) at a spaced donor.

If the head is positive, every copied spacer still has head
zero, and its owner and next entries lie in the affine donor
interval including its upper boundary. It therefore copies to
a spacer. If there are no spacers in the interval this check is
unnecessary, even for head zero. A failed copy in the native
tape stays failed in the spaced tape: either the zero-cut guard
persists, or a failed read in some matched donor persists.
The end sentinel is needed because an ordinary copy can leave
new spacers after its last matched owner.

## 3. Carry the whole completion sweep

A suitable row is odd of width at least five; both operands of
its completion gap are in its body strictly below the owner.
In either archive every predecessor strictly decreases. Starting
the padded chain at the image of the native upper gap edge
therefore produces the image chain until it stops at or below
the image of the lower gap edge. The two numeric fuels may
differ; both suffice. Discarding the two endpoints and sorting
commutes with the increasing map. Thus matched suitable rows
use the same number of insertion points, with their values
mapped. No spacer is suitable.

At native owner (i), if (u) points are inserted, put
(j=g(i)). Leave (g) unchanged up to (i), insert (u)
consecutive matched addresses (i+kmapsto j+k), and map each
old (x>i) by (x+umapsto g(x)+u). This is again a spacing;
the consecutive owner/next pairs of the emitted faces are
exactly those in the code. For later pre-existing rows the
literal relabeling (x>i) commutes with this update since
(x>i) iff (g(x)>j). Unmatched later spacers keep zero and get
their shifted owner/next. So the two tapes are paired again
after the actual completion, with the updated spacing. Within
the sweep the indices of remaining lower rows have not changed.
Both implementations sweep the same original suitable owners
in reverse order, since spacers add none. Induction gives the
full literal M result. Trailing spacers in that result may be
left in place or trimmed by neutral deletions.

## 4. E and the rank consequence

The raw zero, deletion, successor, limit, and M cases agree
at the trimmed paired terminals under the stated condition.
The native successor and limit terminal shapes keep their
literal 0,1,2 header. Their initial copyability check uses
only the first base row (cut interval ([1,2))), with no
possible spacer. A failed native terminal stays failed as in
section 2. Trimming is important when the source projection is
zero but its counterpart has trailing spacers.

An E opening uses the synthetic triple at the end of each
intermediate tape, with its original positive source (a).
After removing the old terminal, its padded partner may end
with spacers; the original terminal location becomes the end
sentinel. The synthetic padded terminal is placed exactly at
that sentinel. Repeat the positive-head copy law for the
prescribed finite number of rounds, updating the sentinel each
time. This proves the opening law at the **same** E index,
not just along some cofinal subsequence.

For forward rank transport, induct on the native rank derivation,
with the head/interval condition carried through the recursively
chosen spacing. Each actual child in the padded tape is the
corresponding spaced child (up to trailing neutral deletions).
The branches contribute the same zero, successor, or supremum
clause. Extra trailing spacers contribute just deletions. For
reflection, induct on the accessibility of the padded tape in
the transitive closure of its actual call relation. Each native
child has a corresponding **strict actual padded descendant**:
trim the padding tail if needed, take the matching move, and
use its propagated spacing. Induction makes the native children
accessible, hence their parent ranked. Forward transport and
uniqueness of raw rank then give equality. There is no use of
a cut from an unranked child as though it were a literal move.

## 5. Exact failure at head zero

For (P=base+[([0,3,4],1),([0,3,4,5],1)]), insert a
spacer at physical owner 4 between the donor and terminal. The
ordinary head-zero copy changes the new spacer to
([3,6,7]/1), not ([0,6,7]/1): it is now an active triangle.
So even the ordinary copy fails the spacers-only conjugacy.

Rank equality itself can fail. Use
~~~text
P = base ++ [([0,3,4],1), ([0,1,2,4,5],2),
             ([0,5,6],1), ([0,1,3,4,6,7],2)]
~~~
Insert one spacer at owner 4 (shift the former owners 4 onward
by one and keep their bodies paired). The two literal traces
to the base have lengths, including the base:
- native: 6, 6, 8, 7, 6, 5, 4, 3, 2;
- padded: 7, 8, 12, 15, 14, 13, 12, 11, 10, 9, 8, 7, 10, 9, 8, 7, 6, 5, 4, 3, 2.

There are no limit cases on either trace. The native trace has
two successors and the padded trace four. Every other call is
rank-neutral, so the literal ranks are 2 and 4 respectively.
Thus dummy padding alone is not a remedy for the global moving
case; a new argument must account for the active objects created
from spacers by head-zero materialization.

The companion Python audit mirrors the pinned raw definitions
and checks literal classifications, each paired copy/completion
and E, the emitted spacer locations, and both negative controls.
It is not a kernel verification of this paper proof.
