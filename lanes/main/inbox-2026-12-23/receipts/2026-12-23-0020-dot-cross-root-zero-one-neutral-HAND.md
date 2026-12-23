# CROSS-ROOT: rank-neutral missing-address-two suffixes (hand proof; Lean pending)

Claim 2026-12-23-0010-dot-cross-root-zero-one-neutral.md is still active. This is the mathematical checkpoint, not a Lean-completion receipt. The local machine is heavily IO/VM saturated, so the first Lean import has taken >8 minutes. Scratch files exist, but no theorem in this memo is yet promoted to Lean-checked.

## Result and scope

Fix a valid host H and put a = H.length + 1. Call D a gap suffix when every entry in every row of D lies in {0,1} or [a,∞). Assume H++D is valid. No bound on width or suffix length, and no restriction on the host's internal rows.

**Hand proof:** If H is stable, then for every ordinal x,
  HasRankRaw (H++D) x ↔ (there is a finite path of actual uncharged del/M calls from H++D to H) ∧ HasRankRaw H x.

Thus a *ranked* gap suffix has exactly the host rank. The finite path is an exact rank-free termination certificate, not an assumption that the suffix machine terminates. It can be looked for by a deterministic fuelled evaluator using actual Raw.case, dropLast and M. This is not a proof of general_i1, nor a proof that every valid gap suffix terminates.

For an unstable host define S(H,D) as the OR over the actual Raw.case values at H++D.take j for 1≤j≤D.length, testing for true M. Select K=canonical H if S is true, H otherwise. The same exact criterion holds with K in place of H. This is an OR of literal prefix cases, not a speculative analysis of future M output.

## Proof

1. Base-local completion. At seam 3, the predecessor of every allowed high name x≥3 is an entry of its row, hence allowed. A completion chain starts at gapHi, and for a suitable row its lower anchor gapLo is at least 1 (previous A-R crossing-completion lemma). Until stopping, every chain point is >gapLo and is therefore high: the gap excludes 2. Thus all intermediate inserted names are ≥3, including after sorting. The new rows produced by compBlock only reuse old row entries, these inserted names, and new row-own names ≥3. Later rows only bump high addresses. The base itself is unaffected. Induction on completion steps gives closure of gap suffixes.
2. Arbitrary seam. Deflate high addresses by H.length−2, retaining 0 and 1. This is inverse to the existing Lift on the allowed set. The established arbitrary-host Valid and canonical-inflate transport gives canonical(H++D)=canonical H++E where E is a gap suffix at the completed seam. This step includes unstable H: do not assume canonical H=H.
3. Actual copied row. For a final tag t from a gap suffix, t.head is either 0/1 or ≥a. apEntry fixes names below the head; in the low case these are 0/1, and in the high case the copied span begins at cutLo≥head≥a and therefore its source is inside the gap suffix. The middle apEntry branch reads a tag entry (or default 0), hence allowed. The affine branch returns a name ≥the own address of t, which is ≥a. Thus every actual copied entry is allowed. A successful copy leaves the old prefix H and a gap suffix. Its full completion factors as in step 2.
4. No native rank-charged move before the host: the raw successor and limit kinds require the initial triple [0,1,2], and 2 cannot be a gap-row entry. Hence actual cases are only del and M. With stable H, both preserve H and the gap invariant, until the body is empty. Induct on the given HasRankRaw derivation to get a finite uncharged path to H and the same rank of H; the only possible cases inside a nonempty suffix are del/trans. Conversely apply the HasRankRaw.del/trans constructors backwards along any finite certified path from the ranked H.
5. Unstable H: if all suffix prefixes are del, delete down to H. Otherwise, delete until the first M encountered scanning from the end. This M performs full completion and hence produces canonical H with a gap suffix at its new seam (steps 2–3). Then stable-host result applies. This proves the selected-host criterion.

## Omega consequence for the same grammar

**Hand proof:** Put a native omega pointer over any nonempty valid base-local gap body D and arbitrary valid H, using existing packetOmega. Its E child at n is packetIter H D (2^(n+1)). Each repeated body is an affine Lift with 0/1 fixed. The existing case-inflate transport gives S(H, shifted D)=S(base,D); since every nonzero repetition consists of those shifted copies, prefix scan OR is S(base,D), independent of n.

If the omega is ranked, each child has the selected-host rank by steps 1–5; uniqueness makes all its f(n) equal, and their supremum is the same value. Conversely if the selected host has rank x and for every n the actual uncharged evaluator terminates at that host from the n-th dyadic child, construct HasRankRaw.lim with constant x. No uniform finite fuel bound is presumed.

## Low-cut application

**Hand proof:** For H++[([a,i,i+1],1)], i=H.length+1 and a=1 or 2, actual copy takes the suffix H.drop(a−1), mapping every x<a to x and every x≥a to i+x−a. Thus all appended entries are 0/1 or ≥i, and the successful tag is M. Completion produces canonical H with a gap suffix. If ranked, this tag has exactly the canonical host's rank. More generally, any actual M whose copied image has this gap property is rank-neutral conditional on ranking. This identifies a distinct grammar not captured by pure high/leaf shadows and not limited to bounded widths.

## Remaining mathematical issue

Prove finite termination of the gap machine without assuming a rank. For omega, this means termination on every actual dyadic child; the result above does not imply it. This may be valuable as a rank-free obstruction: a counterexample within this grammar, with a ranked selected host, is exactly a nonterminating deterministic del/M traversal. This does not settle the CROSS-ROOT general raw translator or I-1. No numerical ordinal examples below ε₀ are asserted here.

Lean module(s) currently being checked in scratch; standalone receipt, axiom output and exact deliverables will follow before closing claim, if the local machine permits.
