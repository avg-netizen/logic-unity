# I1 gain 2: the collapse route — move half and both counterexamples cleared; `unitLeaf` needs bookkeeping (draft)

2026-12-15 · Claude subagent (Lean), lane "collapse route" after A-R1044. Continues A-R1028,
A-R1036, A-R1041, A-R1044 (`drafts/I1-GAIN2-{BODY,NATURAL,TOWER,RELATIVE}-draft.md`). New files only:

| File | Lines | Content |
|---|---:|---|
| `lean/LogicUnity/CrossRepo/Gain2CollapseSys.lean` | 124 | abstract collapsing system `CollapseSys` (levels `Om`, collapse `psi`, hull `Hull`); `absorb`, `iterate_absorb`, closure, `lev` |
| `lean/LogicUnity/CrossRepo/Gain2CollapseSem.lean` | 99 | the collapse reading `val` on **`DeepRequests.Term`** (all 5 zones, all 8 constructors); root value `V` |
| `lean/LogicUnity/CrossRepo/Gain2CollapseLift.lean` | 274 | `val_lift` (lift invariance), `val_lt_Om`/`prefix_lt` (every prefix has a level), `envOf` |
| `lean/LogicUnity/CrossRepo/Gain2CollapseMove.lean` | 356 | **`move_le`**: all 11 move rules, every zone; `root_move_le` |
| `lean/LogicUnity/CrossRepo/Gain2CollapseLim.lean` | 200 | `lim_le` (all 11 limit rules, `unitLeaf` under `GenForests`); `supLawful`; `gain_two_le` |
| `lean/LogicUnity/CrossRepo/Gain2CollapseCounter.lean` | 144 | `CounterA.unit0_cleared` (A-R1036), `CounterB.mark0_cleared` (A-R1044's configuration) |
| `lean/LogicUnity/CrossRepo/Gain2CollapseBlock.lean` | 125 | `no_total_unitLeaf`, `V_blockRoot`, `gain_two_le_explicit`, `blockTerm_gap` |

`lake build LogicUnity.CrossRepo.Gain2CollapseBlock LogicUnity.CrossRepo.Gain2CollapseCounter`
(9432 jobs) succeeds. No `sorry`, no `native_decide`. Every printed theorem uses only `propext`,
`Classical.choice`, `Quot.sound`. Checks ran under `timeout` (no `ulimit -v`).

Grades: PROVED = kernel-checked here. CONJECTURE = argument on paper.

## 0. Outcome against the halting condition

**No unconditional bound below ω₁.** The lane stops at the third halting branch, with one
qualification.

* PROVED, for every collapsing system `S`:
  * the move half of `SupLawful` on the **whole real grammar** (`move_le`);
  * both earlier counterexamples are cleared (`unit0_cleared`, `mark0_cleared`);
  * 10 of the 11 limit rules.
* The 11th limit rule, `unitLeaf`, is PROVED under one stated hypothesis `GenForests S`.
  With it, `supLawful` holds and gives `gain 2 ≤ ω^(ω^ψ_0(L_b, 0))` (`gain_two_le_explicit`).
  `L_b < Ω_2` is written out.
* Two structural inputs remain:
  1. `CollapseExists := Nonempty CollapseSys`. This is the standard Buchholz–Rathjen hull
     construction (CONJECTURE here, not formalized).
  2. `GenForests S`, Buchholz's normal-form/`C(α)` bookkeeping.
* **Qualification.** `GenForests` is probably **false** for the minimal hull (CONJECTURE, §5).
  `blockTerm_gap` (PROVED) shows the reason inside `block` itself. So the conditional bound
  is likely vacuous as stated. The real missing piece is a re-designed collapse argument
  that carries the arguments of inner high-level units. §5 states what it must satisfy.

## 1. The collapsing system (`Gain2CollapseSys`; PROVED lemmas, abstract structure)

`CollapseSys` has three parts:

* levels `Om : ℕ → O`, strictly increasing, each `Om (s+1)` closed under `+` and `ω^·`;
* a collapse `psi v α I` (level `v`, argument `α`, parameter `I`);
* a hull `Hull v α γ`. It contains `Iio γ` and every `Om k`. It is closed under `+`, `·`,
  `ω^·`, and under `psi w ξ η` for **generated `ξ < α`**.

The defining axiom is `psi_closed`: `Hull v α (psi v α I) ∩ Iio Om(v+1) ⊆ Iio (psi v α I)`.
The remaining axioms:

* `Om v ≤ psi`;
* `I < psi`;
* `I < Om(v+1) → psi < Om(v+1)`;
* monotonicity in `α` and in `I`.

`psi` is only *non-strictly* monotone in `α`. Strict growth holds on generated arguments:

* `absorb`: `ξ < α`, `ξ ∈ Hull v α γ` and `η < γ` give `psi v ξ η < γ`, where
  `γ = psi v α I`;
* `iterate_absorb`: every finite iterate `(psi v ξ)^[n] I` stays below `γ`.

`CollapseExists` is a `def`, not an axiom. Everything below takes `S : CollapseSys` as a
parameter.

## 2. The collapse reading (`Gain2CollapseSem`, `Gain2CollapseLift`)

Frames are read as **uncountable symbols, not points**. The environment `E : List ℕ` gives
each frame its symbol index; frame `c` reads `Ω_(E c)`. All constructors except units are
ordinal arithmetic. `Ω` below is the innermost symbol.

| Zone | Clauses |
|---|---|
| Items | `node i k ↦ i + ω^k`; `req c i k ↦ i + ω^(Ω_c + k)` |
| Forests | `node l k ↦ l + ω^(Ω + k)`; `req c l k ↦ l + ω^(Ω + Ω_c + k)`; `mark l b ↦ l + b`; `nil ↦ 0` |
| Bodies | `nil ↦ ω^(Ω·2)`; `node b k ↦ b·ω^(ω^k)`; `req c b k ↦ b·ω^(ω^(Ω_c + k))`; `copy b k ↦ b·ω^(ω^(Ω + k))` |

**Units.** `unit i l` with prefix value `I` collapses at level `μ = max(owner cap, lev I)`.
Here `lev I` is the least `v` with `I < Ω_(v+1)`. The unit's own frame gets the symbol
`Ω_(μ+1)`. Its value is `ψ_μ(⟦l⟧, I)`.

**`om` and `kf`.** `om` denotes its move result (equality). `kf` denotes its move result with
the material replaced by the frame symbol.

Two design choices carry the proofs:

* **The level comes from the prefix value, not the depth.** No move changes a prefix, so the
  environment is constant along every move below a frame.
* **Lift invariance (`val_lift`, PROVED).** A captured list moved deeper has the same value
  after `Term.lift`:
  * its internal frames take their symbols from their own prefixes;
  * its outer reads are unchanged.

  A depth-indexed collapse would raise a copied unit to a higher level. Its value would then
  pass the frame symbol, and atom domination would fail.

`prefix_lt` (PROVED): every Items value is below `Ω_(maxE+1)`. So every prefix has a level,
and **every frame's list lies strictly below its own symbol**. This is (AD) in symbol form.

## 3. The move half (`Gain2CollapseMove.move_le`, PROVED)

Hypotheses of `move_le`:

* `Term.Move fs own t u`, in any zone;
* `WF fs` (owner caps point outward);
* the scoping hypotheses of `classify`.

Conclusion: `val u ≤ val t`. By rule:

* **Congruences** (`node`, `req`, `unit`, `mark`, `deep`): monotonicity of `+`, `·`, `ω^·`, and
  of `ψ` in its argument.
* **`unit0`** (`unit0_le`): the material `X own i i` is generated from `I` by `+` and `ω^·`.
  `ψ_μ(0, I)` is closed under both, and lies above `Ω_c` for a request-form owner.
* **`mark0`, `copy`, `kf`, `reqLeaf`** (`mark0_le`, `copy0_le`, `kf_le`, `reqLeaf_le`,
  with `inner_frame`/`outer_frame`): the material is the captured list.
  * Its value at the landing place equals its value at home (`val_lift`).
  * That value is below the frame symbol (`prefix_lt`).
  * A request-form cap reads a strictly smaller symbol.
* **`om`**: equality.

`root_move_le` is the `move` field of `SupLawful`.

**The two counterexamples (`Gain2CollapseCounter`, PROVED).**

* `CounterA.unit0_cleared`: the same term and move as A-R1036's `unit0_raises`, now with
  `V u ≤ V t`.
  * `K = unit j nil` reads as `ψ_1(0, ω^Ω_1)`.
  * Its material `node j j = ω^Ω_1 + ω^(ω^Ω_1)` lies below it by closure.
* `CounterB.mark0_cleared`: A-R1044's configuration realized in the grammar.
  * Frame 0 is the root unit.
  * Frame 1 is `unit L1 (mark nil nil)` with `L1 = node (req 0 nil nil) nil`, inside frame
    0's marker body.
  * The move is `mark0` in frame 1's forest.
  * The material `ω^(Ω_2 + ⟦L1⟧)` is below the atom `ω^(Ω_2·2)`, since `⟦L1⟧ = ω^Ω_1 + 1 < Ω_2`.

**Why both pass.** The collapse reads its whole argument, and frames carry no evaluation
points. A-R1036's failure (a unit freezes its list at a bottom while the material rereads at
larger points) has nothing to act on. So does A-R1044's argument-blindness (the material's
second read sits at a bottom raised by the forest argument). The material/atom comparison is
an ordinal inequality between terms over the same symbols.

## 4. The limit half (`Gain2CollapseLim`)

`lim_le`: for `Term.Lim t f`, every child is below the parent, in every zone and environment.

* **Ten rules** (5 congruences; `nodeLeaf` and `reqLeaf` in every zone; `markLeaf`;
  `copyLeaf`) are arithmetic. `rep_add`/`rep_mul` compute the iterates, and the bounds are
  `x·2^m ≤ x·ω` and `y^(2^m) ≤ y^ω`. PROVED.
* **`unitLeaf`** iterates the collapse itself.
  * The children are `(ψ_μ(L, ·))^(2^m)(I)`: the level stays `μ` along the iterates (`key`).
  * The parent is `ψ_μ(L + ω^Ω, I)`.
  * This is `iterate_absorb`, and it needs `L ∈ Hull μ (L + ω^Ω) (parent)`.
  * `GenForests S` asserts this at every `unitLeaf` redex.

`supLawful` (PROVED under `GenForests`): `V` is sup-lawful on all scoped roots.
`gain_two_le`: `gain 2 ≤ V blockRoot`.

`V_blockRoot` (PROVED): `V blockRoot = ω^(ω^ψ_0(L_b, 0))`, where:

* `L_b = ω^(Ω_1·2)·ω^(ω^(Ω_1·2)) + ω^(Ω_1·2)·ω^(ω^(Ω_1 + ψ_1(L_K, 0)))`;
* `L_K = ω^(Ω_2·2)·ω^(ω^(Ω_2 + 1))`;
* `L_b < Ω_2` (`Lb_lt`).

## 5. Where it stops: the bookkeeping

**`no_total_unitLeaf` (PROVED).** Suppose a collapse `ψ` has these properties:

* it is monotone in the argument;
* it is strictly inflationary in the parameter;
* it maps parameters below `Ω` to values below `Ω`;
* it satisfies the `unitLeaf` inequality `ψ(L, ψ(L, I)) ≤ ψ(L + Ω, I)` for **every** `L`.

Then no such `ψ` exists: `β ↦ ψ(Ω·β, 0)` would be strictly increasing into `Ω`. This is
A-R1041's remark on strictly increasing collapses, now a theorem. Some side condition on the
argument is forced. Only countably many forest values occur, so a side condition is
consistent in principle; Buchholz's `C(α)` is the standard one.

**`blockTerm_gap` (PROVED).** `block`'s forest contains the level-1 unit `K'`. The collapse
argument of `K'` satisfies `L_K ≥ Ω_2 > L_b + ω^Ω_1`. So at a `unitLeaf` redex over this
forest, the naive argument breaks Buchholz's normal-form condition (inner arguments below
the outer one).

CONJECTURE: for the minimal hull, `K'`'s collapse value is then not generated, and
`GenForests` fails on descendants of `block`. The descendants reach `unitLeaf` redexes over
such forests: `mark0` at `block`'s top frame has material `nil`, so it produces `node x nil`.

**What a repaired argument `Â = H + ⟦l⟧` must satisfy** (paper analysis). For the proofs
above to survive:

* (a) lift invariance;
* (b) `H` non-increasing along moves, including **materials**, which bring the captured
  list's units into the forest;
* (c) no growth along `unitLeaf` chains. The chain's prefix contains the previous iterate,
  so `H` must not count the prefix's own top-level collapses;
* (d) `H` generated in the parent's hull.

Two candidates fail (CONJECTURE, paper arguments):

* **Raw-argument headers**: `H` = max of inner arguments over units whose value exceeds a
  threshold `max(I, Ω_μ)`. These satisfy (a)–(c), but they put raw inner arguments into `Â`
  without the shielding that a lower-level collapse gives in Buchholz's `G_v`. Then (d)
  fails through units that sit beneath a free value.
* **Symbol headers** `Ω_(N+1)`, with `N` the largest symbol in scope. These satisfy (d),
  but fail when an inner unit has the same `N` as the outer one.

The missing lemma is therefore a semantics-level `G_v(α) < α` invariant. It is not a
property of `ψ` alone.

## 6. Position

* Lower side, unchanged: `Wd < gain 2` (A-R1029).
* Upper side: `gain 2 < ω₁` (A-R1041).
  * New conditional bound: `gain 2 ≤ ω^(ω^ψ_0(L_b, 0))`, given `CollapseSys` and
    `GenForests`. Per §5 this is probably vacuous as stated.
  * CONJECTURE (heuristic): with the bookkeeping repaired, the root argument must carry
    `L_K ≈ ω^(ω^(Ω_2+1))`. That suggests a bound of the shape
    `ψ_0(ω^(ω^(Ω_2+1)) + L_b) < ψ_0(ε_(Ω_2+1))` in Buchholz's notation, above
    Bachmann–Howard. With the naive argument, `L_b < Ω_2` would give `< ψ_0(Ω_2) = BHO`.
    Nothing here decides between them.
* What changed:
  * Atom domination (AD), the blocking lemma of A-R1028/1036/1041/1044, is **solved**. Read
    frames as symbols, and choose levels from prefix values so that copying is
    lift-invariant.
  * The whole move half holds on the real grammar.
  * The difficulty has moved entirely to `unitLeaf` absorption: Buchholz's `C(α)`/`G_v`
    bookkeeping, which A-R1041 predicted.
* Next, in order:
  1. Design `H` satisfying (a)–(d). Use Buchholz's `G_v` with shielding by lower-level
     collapses, and count units syntactically per frame read, not per position.
  2. Re-run `move_le`/`lim_le` with `H`. Only the `unit` congruence, the material cases and
     `unitLeaf` should change.
  3. Formalize `CollapseExists`: hull = closure of `Iio γ ∪ {Ω_k}` under countably many
     finitary operations, `|Hull| ≤ ℵ_v`, `Ω_(v+1)` regular, recursion on `α`.
