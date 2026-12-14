# No fixed one-pointer compiler simulates every complete M

The [affine shadow](I1-AFFINE-SHADOW-OBSTRUCTION.md) isolates a
finite test which recurs in any counterexample. Replacing its cutoff
selector by a better fixed rule cannot make this kind of reduction
universal, even if the simulation is allowed arbitrarily many
finite pure moves instead of one E and a cut.

The compiler may assign **any** pure pointer to a nonnative row;
it need not select one of that row's literal entries. It acts
rowwise, keeps the row's owner, and fixes the base and native pure
rows (roots and canonical limit pointers). Both probes below use
actual valid, complete tapes and literal M outputs.

## Two coupled probes

Use the pure address word on owners 3 onward, with 0 meaning root.

* **Forcing.** The initial four native rows are [0,3,0,0];
  append the nonnative row [4,7,8]/1 at owner 7. An affine M
  produces the pure word [0,3,0,0,3,0,0]. To get a new pointer
  to 3 from its unique old donor at owner 4, a pure expansion
  must copy it externally, with cut exactly 4. Pure internal
  rebasing cannot create pointer 3 or 4 at all; the only
  potentially tiny case duplicates a root. Thus the compiler
  must assign 4 to the final nonnative row.
* **Rebinding.** The first two native rows are roots, followed
  by [3,5,6]/1 and the active [3,4,6,7]/1. The latter actually
  moves 3 to 4: its child keeps the first three input rows and
  appends a native root at owner 6 and the same [4,7,8]/1 at
  owner 7. If the compiler assigned d to the donor and p to the
  terminal, this asks for a pure run from [0,0,d,p] to
  [0,0,d,0,4] with d in {0,3,4} and p in {0,3,4,5}.

If d is not 4, its proper frame contains no 4. After the first
step no 4 is present and none can be invented internally. If d is
4, put F=[0,0,4]. A first expansion through p=5 can make a tail
beginning with another pointer 4, but consumes 5. The moment that
first tail pointer changes to a root, a move at its slot has
discarded the old tail and all of its copied 4s. New internal
pointers at that stage are at least 6. Further external copying
of the only remaining 4, at owner 5, would require a cut at 5,
which cannot be recovered. Other first choices immediately
give a cleared tail, the original frame, or a word of all roots.
The proof is by a four-mode invariant, not a finite-depth search.

Lean checks the exact pure reachability obstructions, the two
literal M probes, and
`RawFixedShadowBarrier.no_fixed_one_pointer_simulates_all_M`.
This also rules out simulating with finite pure prefix shortcuts,
since such shortcuts refine ordinary pure reachability. It
does not rule out contextual or multitrack representations,
and is not a counterexample to general I-1.
