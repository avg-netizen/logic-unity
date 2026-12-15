# I1 gain 2: a type-raised body semantics, its limit laws, and the exact blocking lemma (draft)

2026-12-14 · Claude subagent (Lean), lane "construct B, first upper bound for gain 2".
Continues A-R1020 (`notes/A-R1020.md`, `drafts/I1-GAIN2-UPPER-draft.md`). New files only:

* `lean/LogicUnity/CrossRepo/Gain2BodyChurch.lean` (298 lines)
* `lean/LogicUnity/CrossRepo/Gain2BodyForest.lean` (372 lines)
* `lean/LogicUnity/CrossRepo/Gain2BodyUniform.lean` (319 lines)

`lake build LogicUnity.CrossRepo.Gain2BodyChurch LogicUnity.CrossRepo.Gain2BodyForest
LogicUnity.CrossRepo.Gain2BodyUniform` (893 jobs). No `sorry`, no `native_decide`.
Every reported theorem uses at most `propext, Classical.choice, Quot.sound`; the
definitional ones use none.

Grades: PROVED = kernel-checked here. CONJECTURE = argument on paper, not checked.

## 0. Outcome against the halting condition

**No upper bound for gain 2 is proved.** This lane stops at the second halting branch: the
exact blocking lemma, with everything before it proved. The result changes A-R1020's
diagnosis.

* A-R1020 said the obstacle was proving (L1) `markLeaf`, (L2) `copyLeaf` and the limit
  congruences "at every type level". **That part is not an obstacle (PROVED).** Read lists
  as Church numerals, raising one type level per exponent and one base per zone change.
  Then all limit laws of the fragment hold *by definition*, at every level and every base,
  for every choice of frame atoms (§1–2).
* What remains is the **move half**. The moves `mark0`, `copy` and `reqLeaf` reduce to one
  inequality per move: the frame atom dominates the material (PROVED reduction, §3).
  `unit0` is exact (PROVED). The blocking lemma (§4) is to choose the atoms so that this
  domination holds while frames are read at each application. That amounts to a
  naturality (dilator-type) property of the semantics across bases.

## 1. The Church reading (PROVED definitions and laws)

`Gain2BodyChurch`:

* `Fn X d`: the finite types over a base `X` with ω-suprema (`Fn X 0 = X`,
  `Fn X (d+1) = Fn X d → Fn X d`). `Le` is the pointwise order in every argument and
  `sup` the pointwise ω-supremum.
* `P d F x = sup_n F^n x`: ω-iteration at level `d`.
* `Ch A d t F = F^(ω^|t|)` and `Num A d t F = F^|t|` on the `nil`/`node`/`req` part of an
  Items list (`Cn`), by structural recursion. The exponent of a node is read **one level
  up**, applied to `P d`:
  `Ch (node i k) d F = Ch k (d+1) (P d) (Ch i d F)`.
  A request `req c i k` (value `i + ω^(a_c + k)`) reads `k` one level up over the atom
  `A c (d+1) (P d)`, which stands for `(P d)^(ω^(a_c))`. The atoms `A` are **arbitrary**:
  constant frames, or diagonal reads of the evaluation point.
* `Ch_nodeLeaf`, `Ch_reqLeaf`, `Num_nodeLeaf`: the leaf parents are, definitionally, the
  ω-iterates of the child constructor. `Ch_lim_le`, `Num_lim_le` show that every limit child
  is below its parent, at every level and every argument, with no monotonicity hypothesis.
* `val A t = Num A 0 t succ 0` on the ordinals:
  * `val_nil` (= 0);
  * `val_leaf` (`val (node i nil) = val i + 1`);
  * `val_lim` (`⨆ val (f (m+1)) ≤ val t`), the SupLawful limit law for every atom choice;
  * `val_reqLeaf_move`, the request move under atom domination.

`Gain2BodyForest` adds the zone changes. The fragment is the request grammar without the
`om`/`kf` atoms:

* Items: `nil, node, req, unit`;
* forests: `nil, node, mark`;
* bodies: `nil, node, copy`.

The frame depth `n` and owner form `own` are tracked as in `Term.Move`. Over a base `X`, with
`Y = PN X`:

* An Items list denotes a **level family** `PN X = Π e, Fn X (e+2)`: its Church numeral at
  every level.
* A forest denotes an endomap of `PN X`, an element of `Fn Y 1`. Its input is its frame.
  `node l k` is `(P_Y 0)^(ω^|k|)` applied to the forest of `l`, with `k` read over the
  **new base** `Y`, level 2.
* A body denotes a transformer of forests (`Fn Y 2`).
  * `node b k`: `B ↦ B^(ω^(ω^|k|))`, with `k` read over `Y`, level 3, against `P_Y 2, P_Y 1`.
  * `copy b k`: `(P_Y 2)^|k|` applied to the copy step `cstep` and then to `B`. This is
    A-R994's `deepStem`, read as an iteration of the step functional.
  * `nil` and `cstep` read the innermost frame through the atom family.
* `sem` is one structural recursion whose base changes in the recursive calls (polymorphic
  recursion), in a single universe.

## 2. Limit laws (PROVED, `Gain2BodyForest.lim_le`)

For every base, frame depth, owner form, level and atom family, every limit child is below
its parent. This covers:

* the five congruences: `node` in all three zones, `req`, `unit`, `mark`, `deep`;
* all six leaf rules of the fragment: `nodeLeaf` (Items, forest, body), `reqLeaf`,
  `unitLeaf`, **`markLeaf` (L1)** and **`copyLeaf` (L2)**.

The parents are suprema of iterates by `rfl`:

* `sem_markLeaf`: `mark l (node b nil) ↦ P_Y 1 ⟦b⟧ ⟦l⟧`;
* `sem_copyLeaf`: `copy b (node k nil) ↦ P_Y 2 (⟦k⟧ (P_Y 2) cstep) ⟦b⟧`;
* `sem_unitLeaf`.

On the ordinals, `val` satisfies the SupLawful empty, leaf and limit laws for every atom
family (`val_nil`, `val_leaf`, `val_lim`).

Why A-R1020's defect disappears: there, the marker count and the copy increment were
ordinals read at the evaluation point, so nested children re-read them at larger points.
Here the parent of a leaf rule *is* the ω-iterate of the child constructor's functional.
Every frame read sits inside an atom, which is re-evaluated at each application. Church
composition never fixes the point. This is A-R1020's F₀ = Op, F_(d+1) = F_d → F_d made
concrete, with two additions:

* level families `PN`, so that a list is available one level up;
* a change of base at every zone change.

## 3. Moves (PROVED reductions)

* `sem_unit0_none`, `sem_unit0_some`, `val_unit0`: **`unit0` is exact** for both owner forms.
  The material `X own i i` needs the list `i` one level up, and the level family supplies
  it. `forestNil` is `N ⊕ ω^N`, or `N ⊕ ω^(a_c ⊕ N)` for an owner in request form.
* `mark0_le`, `copy_le`, `reqLeaf_le` (ordinary captured owner): the move does not increase
  the denotation as soon as the atom dominates the material at the base and level where
  the material lands. For `mark0` this is level 1 over `PN X`, for `copy` level 2, and for
  `reqLeaf` the list's own level.

## 4. The blocking lemma

**(AD) Atom domination.** Find an atom family, reading each frame at each application,
such that for every move of the descendant class, the atom of the frame read dominates the
material that replaces it. The material is the frame's list, lifted, landing at base `X_d`
and level `e`. Together with §2–3 and A-R1002's `Block.le_of_supLawful`, (AD) gives
**gain 2 ≤ val blockRoot**. Two further steps are needed as well (§5).

Three ways to choose the atoms (CONJECTURE: paper arguments, not checked):

1. **Constant ordinal atoms** `G ↦ G^(ω^κ_c)` fail.
   * A material from frame `c` whose owner is in request form is `req c' x L` with
     `c' < c`. (AD) then needs `κ_(c') + |L| ≤ κ_c`.
   * Units inside the material read their own deeper frames, with atoms `κ_d`, `d > c`.
     So the material's value exceeds `κ_c` unless every `κ` is equal. With a single `κ`,
     `κ + |L| ≤ κ` fails.
2. **Syntactic atoms** fail. Let the atom be the denotation of the frame's own syntactic
   list. Then the moves are exact. But the `unitLeaf` law breaks, because the atoms of
   parent and children differ: in `unit (unit i l) l` the outer frame list is
   `unit i l`, not `i`. Parent iterates read the smaller frame.
3. **Semantic atoms** are the remaining route: the frame is the forest's input, re-read at
   each application.
   * They keep every limit law: the atoms are arbitrary in §2, and a diagonal read of the
     bottom argument is an atom.
   * They give the collapse: a unit's value depends on its input only.
   * The input of frame `c`'s forest lives over base `X_(c+1)`, but the material lands over
     `X_d` (`d > c`). (AD) then needs a **transport** `τ` from numerals over the frame's
     base to iteration counts over `X_d` with `τ(⟦L⟧_X) ≥ ⟦L⟧_(X_d)`.

**First case of (N), PROVED (`Gain2BodyUniform`).** Work over the ordinals with the
hereditary order (pointwise on hereditarily monotone arguments). There:

* Transfinite iteration `itT` satisfies count monotonicity, composition, and
  `(F^γ)^β ≤ F^(γ·β)`.
* `P` satisfies the iteration law `(P d)^β (F^α) ≤ F^(α·ω^β)` (`itT_P`).
* **`Ch_uniform`**: with constant atoms `G ↦ G^(ω^(a_c))`, every `nil`/`node`/`req` list
  satisfies `Ch d t F ≤ F^(ω^|t|)` at every type and is hereditarily monotone.
* **`val_reqLeaf_move_const`**: hence the request move holds as soon as `|L| ≤ a_c`
  (ordinal super-consistency).

So on the `nil`/`node`/`req` fragment with constant frames, `val` satisfies all four
`SupLawful` laws. What (N) still needs is the same statement with units, forests and
bodies inside the material, where the forests' own atoms are diagonal.

**(N) Naturality.** The exact blocking lemma: for every list `L` whose frame reads are
constant at its landing position, and every base `Y`, `⟦L⟧_Y` is bounded by the uniform
iteration `G ↦ G^(ν L)`, where `ν L` is its ordinal value. It must hold hereditarily, on
monotone inflationary arguments. With `τ(N) = G ↦ G^(ν N)`, (N) plus super-consistency at
the ordinal level (frame value ≥ value of its list) gives (AD).

* By §3 and the move table of A-R1020's grammar, every material except `unit0`'s is
  constant at its landing position: its owner cap `c'` is strictly outer. `unit0` is
  already exact.
* (N) is a logical-relations / parametricity statement. Pure Church numerals over constant
  atoms satisfy it, since they are transfinite iterations. The forests' diagonal atoms are
  where it must be checked. This is the dilator-type uniformity Girard introduced to make
  polymorphic numerals set-sized.
* Without (N) the semantic route needs base-polymorphic numerals, which is impredicative
  (System F). The universe needed would grow with the nesting depth of units inside
  exponents and copy lists. Materials can increase that depth along the descendants of
  `block`.

## 5. What else stands between this and an upper bound

1. (N) beyond the `nil`/`node`/`req` case proved in `Gain2BodyUniform`, or another proof
   of (AD).
2. Plumbing to A-R1002's grammar:
   * the `om`/`kf` atoms: define their denotations as those of their move results;
   * `req` in forest and body zones;
   * request-form materials (`X (some c') …`);
   * invariance under `Term.lift`;
   * the `roots`/`kids` zones;
   * the class `P` of `Step0`-descendants of `blockRoot` (closure laws from
     `Gain2StrictDesc.desc0_inv`).
3. A comparison of `val blockRoot` with a known ordinal. This needs a closure ordinal for
   finite-type Church functionals with transport. CONJECTURE (heuristic only): such
   functionals over the ordinals stay at Bachmann–Howard strength (Feferman's replete
   functionals). Comparing with `howardThreshold` (defined through R₁ patterns) would need
   a separate bridge.

## 6. Position

* Lower side, unchanged: Γ(f0) ≤ gain 2 (A-R1023).
* Upper side: none yet. Any (AD)-satisfying atom family yields gain 2 ≤ val blockRoot with
  the Lean here plus the §5.2 plumbing.
* The A-R1020 claim "the laws at every type level are the obstacle" is withdrawn for limit
  laws (PROVED) and relocated to the move half, as (AD)/(N).
