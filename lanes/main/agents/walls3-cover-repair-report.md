# WALLS3 — exactness through row two and the interleaving obstruction

2026-12-19 · Codex · [Lean] CONSTRAINT · [Walls3CoverRepair.lean](../../../lean/LogicUnity/CrossRepo/Walls3CoverRepair.lean)

**Open.** Neither direction of the decision of `HardWallConverseN 3` is claimed. The result narrows the signed obstruction in A-R1602, A-R1609, A-R1611 and A-R1615. It applies to both successor and limit walls.

## What a counterexample requires

Write ≤ₖ for row k. A covering preserves order strictly and keeps all positive row edges on the finite set. Call it minimal if no covering decreases one coordinate while increasing none. Every covering dominates a minimal covering (`exists_minimal_below`). This uses a finite sequence of coordinate minimizations. No simultaneous least copy or uniqueness is assumed.

* In **every pure finite hierarchy of height n ≥ 2**, a minimal covering preserves and reflects rows one and two (`exact_through_two`). This gives another proof of `HardWallConverseN 2` by finite reflection (`two_by_repair`).
* In pure R₃, if a minimal covering f fails to be an isomorphism, there are points of the original finite set with

  ```
  a < b ≤ w < c < z                  b < v
  a ≤₂ b       a ≰₃ b                f(a) ≤₃ f(b)
  a ≤₃ c       w ≤₂ z                b ≤₂ v
  b ≤₁ z       c ≰₁ z                a ≰₃ w
  ```

  This is `interleaved_of_upgrade`. The required edges a → c and w → z interleave strictly. The points w and b may coincide. The theorem permits v = z and does not impose a position of v relative to c. In particular diagrams with no such interleaving always have an isomorphic copy pointwise bounded by any given covering.

* If WALLS3 fails, take the least non-positive hard wall H below the core and δ the supremum of earlier walls. There is a signed top-minimal Y ⊆ [δ·ω,H] with a minimal covering below δ. **Every** minimal covering of Y lowering H has the displayed obstruction and is exact through row two (`walls3_obstruction`). Merely realizing these edges would not refute WALLS3.

## Why the moves work

For a spurious second edge a → b, take the first such b for a. Reflecting [a,b) below f(a) keeps the row-one links to the endpoint. Failure of this move requires a later row-two target c of a with b ≰₁ c. Move the whole row-one component of b in the finite set instead. All incoming edges of level at least two start before a, by the choice of b and row coherence. The two targets f(b), f(c) share the row-two source f(a). Pull a cutoff below f(b) down to f(a), reflect the component from f(c) above that lower cutoff, and push the tuple back below f(b) by bounded back-and-forth (`across`). This lowers b without increasing anything.

For a spurious third edge, `linked` reflects a finite diagram with both positive endpoint links. A single cofinal witness for all links suffices. At the upper endpoint choose a row-one predecessor above the requested cutoff and the finite diagram. At the lower endpoint use right closure of rows one and two. Reflecting [a,b) now gives `crossing_three`.

The second move uses `fork`. Given f(a) <₃ f(b) and a further row-two target D of f(a), one can move a diagram from [f(a),D) cofinally below f(b), retaining row-one links to the endpoint. For any p <₂ f(b), points originally reached by f(a) in row two can be reached by p in the copy. To transfer this through row three, universally quantify p and the cutoff. Ask for a tuple whose conditions hold for every sufficiently high row-two target of p. At the lower endpoint a non-predecessor has a gap, so the test can be vacuous there. A predecessor can use ordinary linked row-two reflection. At f(b) the proper third edge supplies cofinal row-one predecessors, hence cofinal test points for p. Choosing the greatest relevant predecessor in the finite set takes care of all incoming second edges.

Minimality then forces a row-two edge escaping this second move (`escape`). Apply it first at the image of the earliest crossing to obtain w,c,z. Apply it again at the least actual row-three target of f(a) strictly above f(b), including targets outside the finite image. Any escaping source strictly above f(b) would reflect that target to an earlier one still above f(b), or contradict its minimality by coherence in the equality case. Hence b itself has a proper outgoing second edge.

## The earliest crossing

[Walls3FirstCrossing.lean](../../../lean/LogicUnity/CrossRepo/Walls3FirstCrossing.lean) fixes the source a and takes the earliest crossing endpoint in the ambient hierarchy. The endpoint has a common greatest proper predecessor in rows one and two, and no proper predecessor in row three. Its row-two predecessor in turn has a greatest proper row-two predecessor reached by a in row three. [A-R1622](../../../tracks/A-reflection-algebra/notes/A-R1622.md) gives the proof and the restriction on edges crossing this endpoint.

## Remaining gap

The two moves require different endpoint links. Moving a can lose a ≤₃ c. Moving b can lose b ≤₂ v. In the latter move the cofinal test in `fork` supplies row-one links to f(b) and incoming row-two edges from earlier parameters. It does not supply a row-two link from the new image of b to f(b). The displayed obstruction is necessary. I have no proof that it is impossible at a least wall and no witness showing that a signed minimum with this shape beats every positive demand.

## Verification

Checked the module against the project's existing compiled imports at local HEAD `7ab9510` with the pinned Lean toolchain. From `projects/logic-unity/lean` run

```sh
LEAN_PATH=$(sed 's#^#../../../#' ../../gemini-mcp/.lean/paths-* | paste -sd: -) lean -j2 -o /tmp/Walls3CoverRepair.olean LogicUnity/CrossRepo/Walls3CoverRepair.lean
```

Exit 0, no warnings. The five axiom checks for `exists_minimal_below`, `exact_through_two`, `interleaved_of_upgrade`, `two_by_repair`, and `walls3_obstruction` each returned only `propext`, `Classical.choice`, and `Quot.sound`. The subsequent batch build included both WALLS3 modules. All three additional axiom checks passed with the same set.
