# G32: a literal two-insertion completion from the short windows

This tests the three-pin method beyond a forest or an independently
chosen interpolation request. Take the four-row full oneEdge
forest, then append [2,3,4,5,6]/2. This caller is valid,
transient, and itself uses three consecutive source pins.
Its entire tape is therefore certified by the same three-point
windows as the forest construction.

The actual Copied operation replaces the caller by
[0,1,4,5,6]/2. Its literal completion chain has the two
inserted names 2 and 3. The M result is the original
four-row prefix followed by

    [0,1,2,4,5,6] / 3
    [0,1,2,3,4,5,6,7] / 4
    [0,1,2,3,4,5,6,7,8] / 4

Lean checks the call, the two-point chain, and a certificate
of the **whole** completed tape in the same canonical diagram,
with top below the starter's top. The final row has five
source pins. No supplied window for a row with more than
three source pins was used to certify the starter. This gives
a concrete nonforest consequence of the CC₃ construction,
not a method for seeding an arbitrary wide tape directly.

## Parametric version: arbitrarily many live insertions (paper proof)

The concrete checked example is k=4 in the following family.
Let k≥4. Take the single path with root row 3 and nonroot
rows j=4,…,k with predecessor j−1. Append the transient
caller [2,3,k,k+1,k+2]/2 at row k+1. The seed is syntactically
valid: its last row is increasing (k>3), has the correct owner
and next name, and allows step two.

The copy interval is [3,k), so the first copied row is the
root; the caller fixes 0,1, sends 2 to k, and translates the
old interval [3,k] onto [k+1,2k−2]. Thus the copied root at
index k+1 is [0,1,k,k+1,k+2]/2. The other copied rows have
length six and are not suitable. The insertion chain reads the
original path, namely k,k−1,…,3,2,1. It inserts precisely the
names 2,…,k−1. The original root's own completion is empty.
The new final row **of that completion block** therefore has
step k and length 2k+1. Other copied rows can follow it when
k>4. This is one actual M call with k−2 inserted points; the
unbounded width is not manufactured by making independent
interpolation requests.

To certify the seed using CC₃, it is not enough to use the
flat chart at the usual indices: the caller's three source
names 2,3,k are not consecutive for k>4. Instead choose a
main finite CC₃ chart A₀,…,A₆ (with spare caps if needed).
At the main target whose internal three first uncountable
cardinals are A₄,A₅,A₆, build a separate finite branch of k−4
nested hulls. Name A₃ in every branch hull. It is below the
current internal ω₁ so the initial-segment intersection
contains A₃ and the critical point of each branch map is
greater than A₃, even after collapse. Preselect enough finite
reflection depth for the main construction **and** this
branch. The resulting branch chart has increasing points

    A₃ < Y₀ < … < Y_(k−5) < A₄,

followed by the common points A₄,A₅,A₆. Each branch window
moves three successive chart points up by one and fixes A₃
and all the base names. The case k=4 has no Y points. The
actual membership uncollapses in this construction also act
on the ordinal successor of the highest source pin. By
absoluteness their high diagram maps can therefore use the
cap **one past** that pin. This spare successor is important:
a higher-step fact topped at the pin is visible below the
cap, but is not generally visible at the pin itself.

Use A₀,A₁,A₂ at names 0,1,2, A₃ at name 3, the Y list
at names 4,…,k−1, and A₄,A₅,A₆ at names k,k+1,k+2.
The base rows use the main chart. For the root, pull back
the main fact [A₀,A₁,A₂,A₃,A₄]/2 along the branch maps
when the first child point is Y₀. For the first nonroot
row, fix A₃ and advance the last two points along the branch
to A₄,A₅; pull back the main fact with target triple
(A₃,A₄,A₅). Every later nonroot row of the path has a
consecutive target triple on the branch chart (possibly
ending at A₅). Compose branch maps until it becomes
(A₄,A₅,A₆), fixing the base points, and pull back the
corresponding main fact. Use the successor caps just noted
in each pullback. The appended caller uses the main-chart
shift by two from (A₂,A₃,A₄) to (A₄,A₅,A₆); its pins are
consecutive there, even though the raw indices are not.
Thus the same virtual diagram certifies the seed and,
by certified M, the entire completed tape. This proves
conditionally unbounded widths **on literal call paths**
from these short-window seeds, not certification of arbitrary
wide inputs or general I-1.

## Parametric Lean verification

ReflectionDiagramParametricCall now checks the full copy, the
old prefix's trivial completion, the only newly suitable position,
the exact reverse predecessor chain, and the single M call.
For every k≥4 its completion block ends at index 2k−1 (one-based)
with the consecutive row [0,…,2k]/k. This statement is no longer a
finite sweep.

ReflectionDiagramBranchedSpine checks the chart proof too.
Its branch maps explicitly have a cap strictly beyond the last of
the three source pins. The checked pullback transports a **whole**
higher-step fact through those maps while keeping the main-chart
prefix fixed. It certifies the starter for every branch length
and then the entire result, with strictly smaller top.
Only the set-theoretic supply of the main and branch charts
(by the finite nested CC₃ hulls above) remains on paper.
