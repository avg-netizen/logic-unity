# I1 / Candidate A — the request grammar in Lean (continues A-R994)

2026-12-14 · draft · new files only: `lean/LogicUnity/CrossRepo/DeepRequests*.lean` (14 modules, about 2,470 lines) and this note.

Grades: **PROVED** means kernel-checked, with no `sorry` and no `native_decide`. **EXECUTED** means a closed `decide` computation. **CONJECTURE** means not checked. Every `#print axioms` gives a subset of `[propext, Classical.choice, Quot.sound]`.

Spec: `notes/drafts/I1-DEEP-REQUESTS-draft.md`. Reference script: `code/i1_deep_requests.py`.

## 1. Grammar and encoding (PROVED / EXECUTED)

`DeepRequestsSyntax`, `DeepRequestsEncoding`. These were generated from the DeepItems modules and then extended:

- **`req c i k`** (in any zone): a copy request of the unit frame at absolute level `c`. Its children `k : Items`.
- **`copy b (k : Items)`**: units are now allowed under a copy head.
- `om` and `kf` are kept. `omega` is dropped, because its relocation lemmas exist only for ordinary owners.
- Emission carries a **frame stack** (`FWord`, frames `Fr` = owner parent, owner index, cut). A unit pushes a frame. A request row is `reqRow (look st c) p j`.
- The copy head's register reset is `⟨j,p,0,0⟩`. Items read only `p` and `q`, so the rows are unchanged.
- `Owner` has a **form**: `none` for an ordinary node row, `some c` for request form.
- `Term.lift a δ` raises request levels `≥ a`. `Term.X form i k` is the material: `node` or `req`.
- `Term.Ok A n` is scoping. A forest may not name its own frame, because a node in a forest hangs under the unit row and the copy would redirect that cut.

EXECUTED in `DeepRequestsChecks` (`decide`):

- `block_rows`: `owner34.cursor.read blockTerm = ParamChildBlock.block`, with `blockTerm = unit nil (mark kf (copy nil K'))`.
- `tape_flat_one`, `tape_flat_two` and `tape_shapes`: `ParamChildBlockCofinality.tape i n = owner34.cursor.read (rep (unit · (trForest i)) n nil)` for n = 1, 2, 3. The shapes are flatTerm 1 and 2, leaf, depth 3, depth 4, two kids, a unit under a request, and flat+leaf. The A-R985 reading `trForest`/`trBody`/`trAny` turns roots into markers after `kf`, depth-2 nodes into copy heads, and deeper nodes into `req 0`.

## 2. Moves and limits (PROVED, general)

- `Term.classify`: a scoped term is nil, a leaf, has a `Move`, or has a `Lim`.
- `Term.Move.raw`: if `Placed z fs own A c`, `t.Ok A fs.length` and `Stable c.front`, then `∃ n > 0, moves n (c.read t) = some (c.read u)`. This covers every constructor: `unit0`, `mark0`, `copy`, `reqLeaf` with an arbitrary frame and arbitrary owner form, `om`/`kf` (four calls), and the pass-throughs.
  - The lift-invariance of emission (`Term.emit_lift`) makes this work.
  - So does the generalized copy request `Owner.Request.raw`, for either owner form, with `Owner.Capt`.
  - `Placed` carries the captured frames (`FrameAt`).
- `Term.Lim.raw`: `Raw.case (c.read t) = .limit ∧ ∀ m, E (c.read t) m = some (c.read (f m))`. This includes `reqLeaf`.
- `Block.child_rows` (∀ m): the grammar limit of `block` is `ParamChildBlock.read (flatTerm (2^m))`. This agrees with the literal `block_E`.

## 3. Termination and scope (PROVED)

- `Term.Move.ok` and `Term.Lim.ok`: scoping is preserved, under the syntactic context `Ctx`.
- `Term.Move.decreases`: `u.delay (delays fs) own + 1 = t.delay (delays fs) own`. Under a request-form owner with cap `c`, an empty list has delay `ds[c]+1`.

## 4. Exact rank theorem, relative to values (PROVED)

`DeepRequests.Term.rank`: if `V : Roots → O` is `Lawful`, then `HasRankRaw t.rows (V t)` for every `t.Ok Top 0`. The four `Lawful` laws are:

- `V nil = 0`;
- leaf: `+1`;
- invariance under `Move [] none`;
- `Approaches` along `Lim`.

Also:

- `Lawful.unique`: there is at most one lawful valuation.
- **`Block.gain_two`**: if `V` is lawful, then `BOCutSeries.gain 2 = V blockRoot`, where `blockRoot = node nil (node nil blockTerm)` has rows `block` (`decide`). The proof uses `opening` and `compact_rank`.

## 5. What remains (CONJECTURE)

- **A lawful valuation has not been constructed.** This is stage 3. A-R994's base-indexed values are not formalized: `val_b`, the contextual frame values `ρ`, and `(copy b k).act g s = deepStem (−s + val_s k) …`. Two difficulties:
  - Inside a copy-head stem the frame value becomes the evaluation point `s`. `Raises` and the DeepStem convergence lemmas would have to be redone with a first argument that depends on `s`.
  - The move law under a nonzero base and the limit law through a request are unchecked.
- So `gain 2 = ω^ω^(deepStem S Δ 0 OM 0)` remains a **CONJECTURE**. What is proved: it follows from exhibiting any lawful `V` with that value at `blockRoot`.
- Not done: the general (all i, n) tape reading; translating deepStem S into `Hier`/`D`/`OM`.

Build: `lake build LogicUnity.CrossRepo.DeepRequestsBlock` (it pulls in all the modules). The modules are not added to `LogicUnity.lean`.
