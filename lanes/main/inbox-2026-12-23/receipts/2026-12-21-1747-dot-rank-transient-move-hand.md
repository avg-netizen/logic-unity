# RANK (d): the arbitrary-prefix transient move law

**Grade: hand proof from the named checked source lemmas; new Lean replay pending.** The proof concerns the literal N/C/T transient step and Block at an arbitrary supported block prefix. It does not yet identify the rank of the first moved nonforest tape or prove the full N/C/T iterate theorem.

## Exact literal move

Write (i=|P|+1) for the first row address following the frozen prefix (P), and (q) for the first of the six tail rows. The moved suffix is `enc3 x q 0 0 i`, not a new interpretation of the rows. Compared with `pat3 x` after its two base rows, every address at least 3 is shifted by (i-3). The top root rows alone acquire the parent (q) and step 3. To check the equality literally:

- a source top root row is `nodeRow 0 j`, so inserting (q) gives `nodeRow q (j+i-3));
- below it the immediate term has type `Mid`. Such a term, which only has root nodes at its outer level, is independent of its inherited parent slot. Its child from the next level on has the actual new parent as its context. Thus the original zero parent placeholder need not be mapped to (q) in any descendant row;
- `enc3_map` in RawTransfer shifts the whole descendant encoding, leaving 0, 1 and 2 alone. The nested rows here are either N (six entries) or high C/T (all entries at least 3), not low five-entry root rows.

This also proves the same identity for raw suffixes placed over a nonconstant length of old block.

## Why Copied and full M commute

Let (x) be a `Top` term with `steps3 x ≠ 0`. The last branch begins with **two actual child nodes**: a top child followed by a `Mid.child`. If either last child is empty the step count is zero. Unfold these two layers of `enc3`. Whatever the old prefix is, the pattern now has the exact form

`(Y ++ [nodeRow a c]) ++ enc3 z c a 0 (c+1)`

where (a,c) are the two newly placed owner addresses, (3≤a<c), and (|Y|+1=c). The first (Y) contains the whole old block, the six tail rows, and any preceding sibling material. RawTransfer's checked `copied_enc3` acts over precisely this shape, assuming no properties of (Y). It replaces (z) by `M3 z`, with the same (Y); this is exactly the moved `M3 x`. Its proof does not apply the copier to any old block row.

This alone would only prove Copied. To get full `M`, start with the prefix of a Block, hence `Stable`: each old suitable row has empty requests under **any** append, including the moved result. For a newly appended suitable row use RawRank3's `triv_enc3` on `M3 x` under the actual prefix, with (q<i). Thus every suitable row in the copy has empty requests, and the checked `M_of_triv` eliminates the *entire* descending completion sweep. The checked `enc3_last_trans` in the same two-child context gives that the last row remains of kind M; the successful copy rules out deletion. Stability of the old prefix is essential to this proof, rather than a claim about arbitrary ill-formed prefixes.

## Block, at the same rank, in both directions

The relocated suffix of a Top term is a linked sequence of N rows, high C rows, and high T rows at actual owner addresses. The three row shapes satisfy respectively the 6/3, 4/1 and 5/2 step formulas. Their addresses and high entries follow by induction on the ordinary and continuation contexts of `enc3`, tracking the increasing ancestor stack. This gives `Valid` over the old prefix; the same empty-request argument gives `Stable` with arbitrary further suffix.

If the moved source is a Block, its actual `rawStep` 0 goes to the moved child, so `Root.child` supplies the child's Root; functionality of the raw rank gives the same ordinal. Conversely, for a Block at the child, `noDel_move` supplies deletion-freedom at the source and the raw `trans` constructor transfers back exactly the child's rank. Source Valid, Stable and Linked were independent of the rank. Thus this is not merely commutation on prefix-insensitive numeric scores.

## Use and remaining boundary

For a supported family (T) at a block of start (j), let (q=j+|T(j)|). The old block plus `large.op T j` is a Block by `large_sound` and its `Jumps.step`. Its next address is (q+6). Applying the equivalence there carries the child's `Takes` theorem back to the transient source for the *same* ordinal function. Ordinary-rank invariance (t_3(M_3x)=t_3(x)) follows independently from raw rank uniqueness and the absolute `M_pat3` theorem.

This eliminates the specified transient-step obstruction on paper. It is not the full tail-change Sound theorem: the general N/C/T successor/limit identification, template shift, and the nested family of ordinal functions still have to be integrated. The memo does not claim a new exact width-six ordinal bound or use finite-walk evidence as a proof.
