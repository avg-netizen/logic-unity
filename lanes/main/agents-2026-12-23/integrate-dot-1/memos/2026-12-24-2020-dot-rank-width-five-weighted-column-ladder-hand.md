# RANK W / weighted column ladders: arbitrary donor interval lengths (hand theorem)

Claim 1936, follow-on to 2016. **Hand proof, not yet Lean.** This strengthens the isolated seam theorem in a way relevant to the actual D-family: a header gap may carry arbitrarily many nested relay rows, not just one-row aliases. The key is variable-length normalization with a finite well-founded expansion measure.

## Fixed ladder below a seam

Let H be valid, stable, ranked, p=|H|+1. A level j header consists of four names h_j<b_j<c_j<d_j<p, with d_(j-1)<h_j. At level 0 take header (0,1,2,3). At j>0 require the *actual donor intervals* in H:

- each row at index i in [b_j,c_j) is the lower-level node [h_(j-1),b_(j-1),c_(j-1), h_j,i,i+1]/3;
- each row at i in [c_j,d_j) is the lower-level face [h_(j-1),b_(j-1),c_(j-1),d_(j-1), h_j,b_j,i,i+1]/4.

Empty intervals are excluded. In contrast to Header/Ladder in checked module Alias, c_j and d_j need not be immediate successors. This is a literal repeated-donor form, not an arbitrary interval with a known rank.

After H let every row be one of: native root [0,1,2,i,i+1]/2; a node at any fixed ladder level j with high dynamic anchor a>=p; a face at any level j with two dynamic anchors b,c>=p. All actual dynamic anchors are strictly below their own row. The source tape is assumed valid and stable.

## Exact literal macro expansion

At last node_j with j>0, the cuts are b_j,c_j. Its actual ap fixes every lower header name, sends h_j to a, and sends x>=b_j to i+(x-b_j). Hence copied is the prefix plus c_j-b_j consecutive node_(j-1) rows, all with anchor a. They are all even, so M inserts nothing. This is the literal dynamic row identity, with no dependence on rank.

At last face_j, the cuts are c_j,d_j, ap sends h_j to b, b_j to c and x>=c_j to i+(x-c_j), again fixes every previous-level header name. The exact M result is d_j-c_j consecutive lower-level face rows with the same dynamic anchors b,c. Level-0 face is the single M alias to a native pair (checked in AliasChain); level-0 node is the native limit pointer.

## Weighted normalization

Give root weight 1, node level 0 weight 1, face level 0 weight 1. For j>0 define N_j=(c_j-b_j)N_(j-1), F_j=(d_j-c_j)F_(j-1). For each original suffix address x let f(x)=p+sum of weights of original rows before x (within the suffix); f fixes the earlier prefix. At x replace node_j by N_j consecutive standard native pointer rows aimed at f(a); face_j by F_j consecutive standard pair rows with aims f(b),f(c); root by one native root. The result Q is an inflated RawPairEncoding word, hence ranked by pair_patterns_ranked and frozen-suffix rank attachment. All dynamic addresses are above the frozen seam. No root row in the suffix has a moved suitable gap.

## Simulation, with exact stuttering

When a last higher-level macro expands, the expanded normal word is literally unchanged: it replaces one block of N_j (or F_j) native rows by the concatenation of lower-level blocks of total the same weight. The weighted coordinate map agrees before and inside that block by prefix sums. A face_0 alias likewise keeps Q unchanged. In each such macro M step the finite integer potential sum(weight*macro-depth) strictly decreases: node depth j, face depth j+1, root depth 0. This is the key proof of fiber accessibility, despite unbounded donor lengths.

When the last row is native it has weight 1 and the standard raw call commutes with the weighted normalization:

- deletion/successor remove exactly the same final native row;
- limit E copies a suffix with all dynamic names affinely shifted and all lower headers fixed. The copy of each old macro row has the same weight. Therefore cumulative sums translate on the entire copied interval by the expanded total donor length; the corresponding native E copies the entire expanded block. Induct on the requested iteration number;
- a native pair M uses a donor interval from c up to i-1. The normalized donor interval [f(c),f(i)) is exactly the concatenated expansion of those rows. Unsupported dynamic addresses strictly between b and c correspond exactly to unsupported f-addresses; intermediate own/next addresses in copied expanded rows lie wholly in the affine donor band. The actual and normalized copies block together or transform the same expanded dynamic targets. Old header names are fixed. All suitable copied rows are native roots (gap high 2, strictly lower than the moving head), so completion is silent in both tapes.

Thus on the actual macro cone every edge either gives an actual native edge on Q or keeps Q fixed and decreases the finite weighted macro depth. Well-founded induction on the accessibility of Q and, inside a fixed Q, ordinary induction on the finite potential proves accessibility of the actual tape. The same induction with literal rank constructors proves exact equality of rank, since stuttering edges are M and nonstuttering edges match native successors/limits/transients/deletions. This argument is stronger than a merely nonincreasing ordinal bound: native M and limit may preserve the ordinal, but their *actual* call relation is accessible.

## Scope and next attack

This is a genuine arbitrary-length generalization of the one-row header ladder, with changing address representations, not a finite test. It still requires **all** dynamic pointers to stay >=p and the source header donor intervals to be fixed in H. D2's crossing can shift c,d while retaining h,b. The copied macro row then invokes a *gapped* header whose donor intervals may have been enlarged. The above theorem can handle the resulting arbitrary gap once those donor blocks really are repeated lower-level rows and the revised header can be parked in a ranked prefix. The missing global induction is on crossing activations: ensure each copied header either lands as an admissible new lower-level block or returns to a previous marked frame without expanding an unbounded new family. The rank of D2 is not proved by this theorem. Next formalize exact macro interval calls and the fixed-seam weighted evaluator, then test the actual boundary row of D2.

No numerical ordinal claim or GitHub change. Lean check remains pending after machine slowdown, so this is clearly graded hand only.
