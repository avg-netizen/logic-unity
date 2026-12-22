# RECOVER — unlabelled patterns on critical names are the same for every action; patterns on arbitrary points are not; literal labels separate movers

21 December 2026 · Claude lane recover (Fable 5.2) · [Lean] Candidate A · Component 2 and the recovery clause of the completion test · Roadmap Queue RECOVER

**Setting.** An *action* is a well-order α, an embedding algebra E on it, a composition C with Laver's four laws, and a generator j. Its programs are `eval C j w` for `w : Code` (application and composition). A *pattern* on an index set ι is an order relation on ι and, for each code, a relation on ι. A tuple x : ι → α *shows* P on a set W of codes when x i < x k ⟺ P.lt i k and, for w ∈ W, act(eval w)(x i) = x k ⟺ P.move w i k (`Pattern`, `Shows`). No point carries a label, and both positive and negative facts are recorded.

Two unlabelled observation classes:

- **named** (`ObservesNamed`): the points are critical points of programs, x = γⱼ ∘ n;
- **full** (`Observes`): the points are arbitrary.

`H : Leveled` is assumed wherever the tables are used; at a limit rank it is a theorem (A-R1837).

## Proved [Lean]

[RoadRecoverPattern](../../../../../lean/LogicUnity/CrossRepo/RoadRecoverPattern.lean), for all actions on all well-orders:

1. **The named class has the trivial invariant.** `named_invariant`: for any two actions (E, C, j) and (E′, C′, j′), on any two well-orders, and all ι, W, P:
   `ObservesNamed C j W P ↔ ObservesNamed C′ j′ W P`.
   `observesNamed_iff` gives the common value: P is a named pattern iff it agrees on W with `table H n` for some n : ι → ℕ, where `table` has order n i < n k and graphs index(w · numeral(n i)) = n k. `programs_invariant` adds equality of programs and the order of their critical points. This is A-R1629 `action`, `equality`, `critical` put as an iff between two actions; it extends A-R1870 from two generators of one rank to any two actions.
2. **The initial model is the common part.** `initial_observes_iff`: the full patterns of the initial model on ℕ are exactly the named patterns of any action. `initial_least`: every action shows every full pattern of the initial model.
3. **Application carries full patterns upward.** `eval_app`: eval (a·v) w = a · eval v w. `shows_app`: x shows P for v iff act a ∘ x shows P for a·v. `observes_app`: `Observes C v W P → Observes C (a·v) W P`. This uses only the laws (no `Leveled`).
4. **The full class separates actions that have the same named observations.** `separation`: in the initial model the generators g and g·g have the same named patterns, g·g shows every full pattern of g, and the one-point pattern `fixedPoint` (a point fixed by the generator) is shown by g·g and not by g (`root_moves`: g moves every point; `square_observes`: j·j fixes crit j in every action). So the converse of 3 is not a consequence of the laws. `separation_below`: the same against any action with a point below crit j.

[RoadRecoverRank](../../../../../lean/LogicUnity/CrossRepo/RoadRecoverRank.lean), for movers = nonidentity elementary self-maps of a limit rank (`universeAlgebra`):

5. `cross_rank`: every two movers, **at any two limit ranks and in any two universes**, satisfy `SameObservations`: program equations, order of critical points, action on critical names, the image facts on named lists and the joint rows on named sequences (the five fields of `Hierarchy.Observations`). `rank_named`: the same for named patterns.
6. `rank_initial`: every mover shows `fixedPoint` (its critical point is above ω, `Strong.above_omega`); the initial model does not; their named patterns agree. `rank_app`: item 3 for movers.
7. `literal_separates`: for every mover z there is a mover w of the same rank with `SameObservations z w` and act z ≠ act w as functions on the ordinals below the rank (from A-R1870 `finite_variation`; this w is the program z ∘ uₙ of z).

## Answer to the target

- **Named class: every action induces the same observations.** The invariant is empty. Nothing about an individual action is recovered from unlabelled patterns on its own critical names; what is recovered is the table data, which is the full pattern set of the initial model (items 1, 2, 5).
- **Full class: not constant, and bounded below by the initial model.** It separates the initial model from every mover (item 6) and separates two generators of one algebra (item 4). No explicit invariant for it is proved.
- **Labelled classes.** The first class shown to separate two movers of one rank is the action on ordinals taken as literal labels (item 7); it needs both movers on one order with common labels, so it is not a pattern observation. The exact iff there is already filed: A-R1875 `unary_recovery` (u = v iff all unary probes at the cuts κₙ₊₁ of one reference orbit agree) and `one_subset` (u = v iff the literal ordinal actions agree and the probes of one fixed subset per cut agree).

## Not proved

- **[hand] For movers a, v of one rank, a·v and v show the same full patterns with finitely many points and codes.** One direction is item 3. For the other, let y show P for a·v on a finite W, take d above all y i, and codes c_w ∈ V_o of the programs eval v w on V_d. Then a(c_w) codes eval (a·v) w on V_{a(d)} (as in `Strong.product`), the statement "some tuple of ordinals in D shows P for the coded maps" is first-order in D and the c_w, it holds at (a(V_d), a(c_w)), hence at (V_d, c_w). Not formalized: it needs the evaluation of several codes at one tuple inside a `Form`, which `Pass` does not give directly. With A-R2361 `factors` it would follow that the full patterns of a mover v = p⋆w depend only on its reduced mover w.
- **Open: do two movers always show the same full patterns?** Known in common: the patterns of the initial model, `fixedPoint`, and closure under items 3 and the hand step. A positive answer would make the full class constant on movers while it separates them from the table model. A negative answer needs one finite pattern and two movers; none is known. The repository has no elementarity statement for the structure (ordinals, <, program actions) between two different movers.
- **Open: whether the literal ordinal action alone determines a mover** (`one_subset` needs one further subset per cut).
- **Open: is the action of the generated algebra on its critical names faithful**, that is, does eval a ≠ eval b force act(eval a)(γₙ) ≠ act(eval b)(γₙ) for some n. This is the other reading of "which generated actions induce the same observations" (two programs of one action). Program equality is decided by residues (A-R1629 `equality`); the action on names at table level m sees only min(level, m). [computed, tables A₁–A₉, a throwaway script, not filed] With that cap the action is faithful on A₁–A₃ and not from A₄ on: residues 1 and 9 act alike in A₄. [hand, movers] A left multiple c·a with crit a < crit c differs from a at the last name below crit c, because c moves every point from crit c on. The general case was not settled.

## Checks

- `lake build LogicUnity.CrossRepo.RoadRecoverPattern`: Build completed successfully (3749 jobs), 17:07 CST.
- `lake build LogicUnity.CrossRepo.RoadRecoverRank`: Built (458 s), Build completed successfully (10160 jobs), 19:00 CST; filtered log in `build-rank-2.log`. Two earlier attempts (`build-rank.log`, `check-rank.log`) were killed in the import phase while the disk was saturated; they produced no result.
- All eighteen printed axiom lists are within {propext, Classical.choice, Quot.sound}; `eval_app`, `shows_app`, `observes_app` use propext only. No `sorry`, no `native_decide`, no new axiom.
- `archive/RoadRecoverRank.from-CrossRepo.lean` is a byte-identical copy of the module, moved out of the tree between attempts.
