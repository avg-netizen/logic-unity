# I1-completion, fifth run

Work in progress. The tree accessibility proof in TreeOrder.lean builds.
A tree is a leaf word with a list of children written by appending on
the right. Local arguments can intervene between children. The strict
relation Less permits the final child to be replaced by arbitrarily
many copies of a smaller child, or the bare final child by an accessible
local argument. The key replaces a leaf by a shorter leaf with a copy
of itself as child. The proof uses cons_acc on both copies. Has.map
preserves the actual tree through transport. The residual test and
depth analysis are in progress. HigherTest remains open.

TreeStep, TreeReturn, FaceCut and FaceReturn have now built. Nest.uniform
is the level-independent retained return. Nest.cut_iff reduces the
k=2 test to Seen with word [root] and two extra copies, using
RawLimitCofinal.child_mono. The two jumps and one opening enter a tree
over the third B, at c=b+5. Nest.higher_open is exact via enter_iff,
root_iff and open_iff. Nest.escape proves that this return goes outside
every Level at c on literal paths from startTape 2. Its replacement at
this point is the third B followed by a forest at c and a local argument.
