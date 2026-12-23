# Inert-row erasure: explicit source grammar and raw eraser (hand proof, pending Lean)

This extends the seven-module verified rank-equivalence receipt 0106. The following arguments are hand proofs until the separately named grammar module is checked; do not count them as Lean results yet.

## Syntactic positive-M cone

Let NodeHigh consist of valid tapes after the two base rows whose rows are either entirely ≥3 (high) or exactly ordinary native root/child rows [0,1,2,i,i+1]/2 or [0,1,2,a,i,i+1]/3 with 3≤a<i. Width of high rows is unrestricted.

- A true M tag in this class cannot be a native root or child, because the actual raw case either deletes or has the stated successor/limit kind. It is therefore high, with positive head.
- Remapping by a high tag fixes 0,1,2 and sends every high entry to a high entry; complete-row lengths and steps are preserved. Hence high rows stay high and the native rows retain their shape and own/next convention by validity of the copy. The copy span starts at ≥3, so no base row is copied into the suffix.
- Full completion preserves this grammar. Native root rows have gap 1–2, with predecessor(2)=1, so their inserted list is empty. Native children have even length 6 and are unsuitable. A suitable high row has all gap anchors and inserted names high, and new rows are all high. The shift of later rows preserves all initial 0,1,2 headers and high entries. Thus canonical completion preserves the grammar even if arbitrarily many high rows require real completion.
- Deleting or taking a native successor drops the last row. A native limit has a high pointer a≥3; its E iterations append/copy the high growth tag [a,i,i+1]/1. The same remap argument gives closure under every actual E child. Induction on the number of calls now gives NodeHigh for the entire raw call cone.
- Thus PositiveCone holds on NodeHigh, supplying the hypothesis in the verified pad_rank_iff without global rank existence or assuming the copy cone is M-free.

## A raw tape-only inverse

Define isJunk by length=3, step=1, first entry=0 and own address≥3 (the own constraint protects the first compulsory base row). On valid rows this identifies exactly [0,i,i+1]/1 beyond the base. For any raw tape W define
  eraseAddr(W,x)=0 if x=0, otherwise 1 + the count of non-junk rows among the first x−1 rows of W.
Then eraseJunk W filters out isJunk rows, mapping every remaining address by eraseAddr.

For a valid compact P with NO existing junk and any PadMap f, let W=padFrom f 1 P. No live row is classified as junk after padding: height/step/length and low 0 are preserved, and f fixes 0..3. Every inserted hole beyond the base is a junkRow; no holes occur after base rows 1 or 2. For x≤P.length+1, x>0, W.take(f x−1) is exactly the padding of P.take(x−1), containing x−1 live rows. Thus eraseAddr(W,f x)=x (also for x=0 by definition). For a compact live own address i, W.take(f i) contains exactly i live rows, so its forced next address f i+1 maps to i+1 even if that address is a hole. This is why the final entry must be physically repaired in the padding definition. Every padded row therefore maps back to its compact original, and eraseJunk(W)=P. In particular, if P has PositiveCone (including NodeHigh), HasRankRaw W x iff HasRankRaw (eraseJunk W) x. This adds an intrinsic computable preprocessing step for existing compilers on this promised padded image.

## Exact local obstruction for unrestricted head zero

If the copy tag has first entry 0, positive cutLo, and its copy interval contains an inert row [0,j,j+1]/1, apEntry at 0 uses the named middle branch because 0 is a tag entry below cutLo. It maps 0 to the tag entry at its shifted index (indexOf(0)+step). The step is positive and the tag strictly increasing, so the output is >0. The other two entries are affine and become i+j−cutLo and its physical successor. Hence the copied dummy is now a positive-headed width-three tag, NOT an inert junk row. This directly explains why the exact inert-row copy simulation needs positive-head M; it does not by itself imply a rank difference for a particular tape.

The verified core law remains general on PositiveCone. Universal arbitrary deletion normalization, computing arbitrary valid raw ranks, and general I-1 remain open. Lean draft for these three follow-ups is being checked in scratch; standalone checked receipt will separately identify what is promoted.
