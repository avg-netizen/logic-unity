# I1 / Candidate A — two grammar extensions for an exact gain 2 (A-R985 section 3, G25)

2026-12-14 · draft · new files only: this note and `code/i1_deep_requests.py`.

Grades: **EXECUTED** means computed by `code/i1_deep_requests.py` against `blp.py`; it is evidence, not a proof. **CONJECTURE** means not checked. Nothing here is **PROVED**. No Lean file was written: during this session `lake env lean` could not load `DeepItems*` or `ParamChildBlock`, because a concurrent `lake build` was rebuilding their dependencies (`AstraA7/*.olean` were missing).

## 0. Compiler cross-check (EXECUTED)

The script is a Python copy of the DeepItems compiler (`Tag.row`, `Tag.down`, `Word.emit`, `nodeRow`) together with the ParamChildBlock relocation (suffix at address 8, then `renameBase`). Checks:

- `M^7(compact 2)` equals `block`, i.e. `ParamChildBlock.opening`, row for row.
- `tape (flatTerm 1) 1 = read (flatTerm 1)` holds literally.

## 1. The reading (EXECUTED, 57/57 tapes)

Owner (3,4) is row 4, `pt 3 4`, an ordinary node. Every `tape i n` (`ParamChildBlockCofinality.tape`) for 19 child blocks i and n = 1, 2, 3 equals, literally, the rows of

    stem4 ++ emit(rep (unit · l_i) n nil)   under owner (3,4),

where `l_i = tr i` is built as follows:

- a root node of i becomes a marker after `kf`;
- a depth-2 node becomes a copy head in that marker's body;
- **every ordinary node of depth ≥ 3 becomes `req 0`**: a copy request of the outermost unit frame, whose destination is the row it hangs under;
- units, markers and copy heads at depth ≥ 3 are kept, and they may now sit **under a copy head**.

Also: `block = rows of unit nil (mark kf (copy nil K))` followed by `nodeRow 12 13`, with `K = unit nil (mark nil (copy nil nil))` under the head. Equivalently, `block` is the term with `K' = unit nil (mark nil (copy nil (node nil nil)))`.

## 2. The extensions: constructors

**Unit frames.** Every `unit i l` opens a frame (owner parent, owner index, cut). Frames are numbered by absolute level, with 0 the outermost.

**(a) `req c i k`.** Sibling list i, then the row

    (S_c, R_c, Q_c, p, j, j+1)/3      with (S_c,R_c,Q_c) = frame c and p = the enclosing row,

then children k emitted with registers ⟨j,p,0,0⟩. It is `Owner.Request.copy` of the frame-c owner with destination p (`Capture.lean`). The existing copy head is the special case "destination = marker, c = innermost frame".

**(b) Items under a copy head and under a request.** The children of `copy b k` and of `req c i k` are Items lists. Units are allowed there, not only nodes. A unit under a head has the head as owner: its row is (marker, head, cut, cut+1)/1. The emitter is unchanged; only the zone changes (DeepItems `.kids` becomes `.items`). The owner row of such a unit is in request form, not `nodeRow`.

**Owner form.** The owner row of an Items list is either ordinary (`node`) or a request (`req c`). Both a copy head and a request have request form, with cap c.

## 3. The moves (EXECUTED)

Material for the captured list s of frame F, at the exposed position, is `X(sib, s')`. X is `node` if F's owner row is ordinary and `req c_F` if it is in request form. s' is s with every request level ≥ level(F) raised by the depth difference: absolute rows below the captured owner are kept, rows inside the copy are shifted.

| exposed | result | M calls |
|---|---|---|
| `unit i nil` | `X_own(i, i)` | 1 |
| `mark l nil` | `X_F(l, s_F)` | 1 |
| `copy b nil` | `X_F(b, s_F)` | 1 |
| `kf` | `mark nil (copy nil (X_F(nil, s_F)))` | 4 |
| **`req c i nil`** (new, a) | `X_{F_c}(i, s_{F_c})` | 1 |
| moves inside the children of `copy b k` and `req c i k` | pass through; frames are retained, not reset to `.nil` as in `Move.deep` (new, b) | |

Limits: a last leaf node repeats its parent, `rep (P · k) (2^m) sib`, for P ∈ {node, unit, mark, copy, **req c**}.

Evidence: on all 57 starting tapes the script followed moves and limits along an E-path with random m ∈ {1,2}, comparing every M or M⁴ and every E(·,1), E(·,2) with the compiled term-level prediction. The counts are given in section 6. There were no mismatches and no case in which the term predicted a limit where the rows demanded M. Each run stopped at its call budget, not at a failure. Exercised rules include `req-leaf` with owner forms node and req, and units under heads and under requests.

## 4. Values (CONJECTURE)

Write ρ for the frame values. A frame's value is its list's value **in context**: lists under a request-form owner with cap c are based at ρ[c]. Items get a base value b:

    val_b nil = b,   val_b (node i k) = val_b i + ω^(val_0 k),
    val_b (unit i l) = l.op (val_b i),
    val_b (req c i k) = val_b i + ω^(val_{ρ[c]} k).

This is the only choice compatible with the leaf move (`req c i nil` has value i + ω^(ρ[c])) and with the limit (`rep (req c · k) 2^m`). For a request-form owner, the material identity needs ρ[c] = val_{ρ[c']}(s_c); this is how the contextual frame values are defined.

Copy head with Items children:

    (copy b k).act g s = deepStem (−s + val_s k) b.stem b.val g s.

For children consisting only of nodes this reduces to DeepItems (`deepStem k.val`).

Not checked: `Agree` for moves inside children under a nonzero base, and `Converges` for limits through a request.

## 5. Value of `block` (CONJECTURE, conditional on section 4 and an exact rank theorem for the extended grammar)

In `block` every request refers to the frame of `unit nil …`, whose value is 0. So all request-form materials have node values, and K' is evaluated as an ordinary Items term. Its value is

    val K' = deepStem 1 Δ 0 (action 0) 0 = sup_m val(unit nil (mark nil (bare 2^m))) = S,

the small Veblen ordinal. This uses DeepItems `Lim.copyLeaf` and `candidate_eq_smallVeblenOrdinal`, both cited and not re-checked. Hence

    gain 2 = rank(block) = ω^ω^( deepStem S Δ 0 OM 0 ),

where OM is the operator of `kf` (`kf_op`), `deepStem 0 Δ 0 OM s = it Δ (ω^ω^s) OM s`, successor steps iterate the head block ω times, and limits are suprema (`DeepStem.lean`).

Consistency: at kids value 0 this is already Δ iterated ω times over OM. That lies above the value `leaf_read_rank` assigns to `mark kf nil` (namely `L = ω^ω^(Δ OM 0)`), and it is consistent with S·S ≤ gain 2. Translating deepStem S into `Hier`/`D` notation is not done.

## 6. Run record

`timeout 600 python3 code/i1_deep_requests.py`:

The run took 39 s. Its final configuration has 19 child blocks, including flatTerm 4, so 57 starting tapes.

- Part 0: `M^7(compact 2) == block` is True.
- Part 1: 0 reading mismatches out of 57.
- Part 2: 162 moves agree up to the first limit, with no mismatch.
- Part 3: each start had a budget of 120 calls and stopped at that budget. Results: **4079 moves agree and 5522 limit checks agree (E(·,1) and E(·,2)); 0 mismatches.**

Rules exercised (counts include Part 2):

| rule | count |
|---|---|
| `req-leaf` (owner form node), for frame levels c up to 31 and depths d up to 39 | 1 per pair (c, d), for many pairs |
| `unit0` under node / under req | 398 / 328 |
| `mark0` node / req | 996 / 382 |
| `copy` node / req | 558 / 174 |
| `kf` | 56 |
| LIM req-leaf | 1860 |
| LIM unit / mark / node / copy | 3600 / 1197 / 1443 / 183 |

**Not exercised:** `req-leaf` whose captured frame has a request-form owner (row `X = req c'`). That rule is CONJECTURE only.

## 7. What remains

1. Lean: new `DeepRequests*` modules. Copy DeepItems, then:
   - make `copy b k` and `req c i k` take `.items` children;
   - add frame levels to `Placed`, and an Owner variant whose row is in request form;
   - extend `Move` with `req` leaf and frame-passing `deep`;
   - extend `Lim` with `reqLeaf`;
   - add the base-indexed `eval`;
   - prove `Move.raw` (the raw step is `Owner.Request.raw` with any destination), `Move.agree`, `Lim.converges`, and the exact rank theorem.
2. Prove the section 4 value identities, in particular `Agree` under a nonzero base, which is first needed in tapes with n ≥ 2.
3. Translate deepStem S Δ 0 OM into `Hier`/`D`/`OM` notation (G23 route: F_0 normal, `closed_next`).
