# Brief for Astra: one-start tables of the canonical triple T, on n points

Work from the repository root `projects/logic-unity` (read it freely; write only in this folder, `lanes/astra/R-onestart/`).

T is `RecursiveTriples.T` (`lean/LogicUnity/CrossRepo/ReflectionRecursiveTriples.lean`). Read `ROADMAP.md` (TRIPLES) and
`tracks/A-reflection-algebra/notes/A-R1484.md` first. The laws are strict order, `top_down`, `fuse_at_roof`, `fixedPair`, `incoming`.

**Statement under test.** Assume arbitrarily long finite increasing lists with T on consecutive triples; a normal measure may also be assumed.
For every m and every function μ with j ≤ μ(j) ≤ m there are a < b_1 < … < b_m, with no triples among the b's, such that
T(a,b_j,b_k) holds iff j < k ≤ μ(j).

The aim is the statement for every m, not a list of small cases. We want to know whether it is true, and why.

**Please try to refute it.** Claude conjectured an incomplete list of laws before and you found the missing ones. Look for a law that holds for every
m, or an argument that some kind of μ cannot occur. Crossing roofs (j < k ≤ μ(j) < μ(k)) are the suspicious kind.

**Claude's proposed mechanism, to attack.** Write M(x,y) for the highest roof of (x,y).
1. If every μ(j) is j or j+1, take the least a with a chain property (a generalization of the least limit roof). Claude is writing this in Lean.
2. For wider roofs: give a itself limited incoming pairs. For each j choose p_j < a with M(p_j,b_j) unbounded but M(p_j,a) = w_j exactly, where w_j
   lies just before the first point above a that copies b_{μ(j)+1}. Then T(a,b_j,z) should fail exactly when z passes b_{μ(j)+1}, because the
   responder must send (p_j,b_j) to (p_j,a) and runs out of room.
   The weak point is the other starts x < a with T(x,b_j,z): each of them also needs M(x,a) to be large enough. Is there a way to control all of
   them, or do they always destroy some μ?

Deliver `REPORT.md`: what is proved, by what argument, and what is only plausible. Mark each claim [Lean], [hand] or [conj]. Lean files are welcome where
they settle something; check them with `lake env lean` from `lean/`. No `sorry`, no `native_decide`. If you find neither a proof nor a refutation, state
the exact lemma on which it turns.
