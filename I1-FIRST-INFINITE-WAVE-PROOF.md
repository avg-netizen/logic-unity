# First infinite-scale wave at C+C: finite-type pumping

Status: **paper proof**, not yet a Lean theorem. The actual native
classification strictly below C+C and the reduction at its cap are
already checked. This argument proves the missing elementary map if
formalized; it does not supply a G35 translated overlap or prove the
unrestricted I-1 programme.

Write ρ=ω^ω, B_h=ρ^(h+1), C=ρ^ω. Let A be the literal signed row
structure on [0,C), forgetting the cap. Below C+C the checked
classification gives exactly the literal finite-scale intervals
(B_h(2i+1), B_h(2i+2)). A row of size l+1, l≥2, is determined by
increasing entries and its enclosing endpoints. Therefore all
arities have the same atomic-game content as order, equality, and
the single ternary step-two relation: for an increasing tuple of
the required size, test the first, second, and last entries.
In particular there are finitely many unpointed d-game types for
each d: recursively record the current finite atomic diagram and
the finite set of child types.

## A family of good finite-depth cutoffs

Fix d and choose a finite m≥d+3. At every finite height h use the
cutoff D_h=B_h·ω^m, and let P_h be the open native structure on
[0,D_h). D_h lies strictly before B_(h+1) and is additively
principal, since it is ω^(ω·(h+1)+m). It is on a limit-index grid
for every k≤h, and is strictly below the first positive endpoint
at any k>h. No literal interval crosses it. Translation by D_h
preserves and reflects **all** finite-scale pairs: by a grid shift
on k≤h and by left absorption on k>h. Consequently for h<k the
strip [D_h,D_k) is exactly a translated copy of P_k, and
[D_h,C) is a copy of A. The same elementary arithmetic shows that
C is a non-crossed cut, [C,C+C) is a copy of A, and the signed
structure on [0,C+C) is A+A.

The ordered sum of ω copies of P_h is exactly the open native
diagram on [0,D_h·ω) with D_h·ω=B_h·ω^(m+1). At each intermediate
cut D_h·j for j>0 the lower scales have limit quotients. The cut is
therefore non-crossed and aligned, all its copies have the same
local diagram, and no larger scale is present anywhere in that
whole open interval. The same statement with two copies uses
D_h·2=B_h·(ω^m·2).

Now present P_h, its ω power, and its double by the **same** tagged
right-closed h-cell chart from the existing finite-scale Lean
construction. The three index orders are ω^m, ω^(m+1), and ω^m·2.
Indeed the h-cell length is B_h·2, and 2 absorbs into each of those
limit indices. The index tag is “first or left-limit”. The
finite-remainder pure ordinal game compares these index orders
for d+2 rounds: they are all nonzero left multiples of
ω^(d+2) and have remainder zero. The first-or-left-limit tag
costs two rounds, and lifting through identical marked fibers
preserves every signed atom. Thus
  P_h ≡_d P_h^ω   and   P_h ≡_d P_h+P_h.
The choice of m is uniform in h; it is **not** enough to use
B_h·ω at unbounded depth.

## Pump to the full cutoff

By finite pigeonhole, choose a strictly increasing cofinal
sequence h_0<h_1<… of finite heights whose P_h have one and the
same d-game type. Partition A at D_(h_j). The first piece is
P_(h_0); the j-th following piece is a translated copy of
P_(h_(j+1)). No rows cross a cut. By ordered-sum composition of
finite games, with the same index ω on both sides, A is
d-equivalent to the sum of ω copies of P_(h_0). This is
d-equivalent to P_(h_0) by the previous paragraph. Composition
along the same two-point index also implies
  A+A ≡_d P_(h_0)+P_(h_0) ≡_d P_(h_0) ≡_d A.
Neither the abstract one-point versus two-point order nor the
degree of a single fixed fold is used here.

For the map fixing below C and sending C to C+C, take any finite
tuple of source parameters, retaining the cap if named, and
choose one D_h above all noncap parameters. The part below this
cut is identical, the middle open tails are respectively A
and A+A by exact translation and the non-crossed C seam, and
the two upper caps are singleton pieces with no incident
visible rows (step one is excluded on both sides). Concatenate
the identity on the pinned prefix, the unpointed middle game
just proved, and the identity on the singleton cap. This
gives every finite game over every retained tuple; hence the
map is elementary in the actual high views.

Apply the checked exact-at-target theorem. The native rows at C+C
are exactly the strictly increasing terminal tuples of length l+1,
l≥2, with head C and roof C+C. In particular [C,C+1,C+C]/2 is a
genuine first infinite-scale row.

This is a terminal map: it fixes the entire initial segment below
its source. It is not the common translated principal tail with
positive displacement shorter than the tail that the G35 orbit
criterion requires.
