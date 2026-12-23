
## (c) Open points

"Closed" means by a module in the repository. "Inbox" means a module that Dot or Gemini reports as done outside the repository; I did not check those.

### Closed by a later entry

| point marked open | note | closed by |
|---|---|---|
| name for G(offset G z + δ) | limit | `increment_named` |
| bases outside the finite window; letters over other bases | increment 1, 2 | `allW_law`, Mixed-recognized bases |
| pointer at the closing row of a closed step | increment 2 | `innerW_law` |
| tapes not starting with the stem: are they Codex's sums? | limit, increment 2 | no: `jstar_outside`; all reach a deletion, `third_shape_junk` |
| ε-step clauses over source-image bases | increment 4 | `Syn.eps` over `Syn.src`, `Syn.reads` |
| the two-function case, words mixing steps | limit, increment 4 | `small_row`, `every_row`, for described steps |
| ω-pointers and sums over the newer clauses | increment 4 | `law_extends`, `covered13_extends` |
| navigator halting on tapes without a name; one least-root normal form | walk 1 | `navD_halts`, `qiNormalizeC` |
| parser completeness, inverse of the image, scan over sources | walk 4 | `parse_complete`, `unK_complete`, `allWS_law` |
| digits, arithmetic on names, composite translator; entry point with `allWS` | walk 4, 5 | `digitsOf_halts`, `addR_settles`, `Compose.nameC_halts`, `Compose.nameR_halts` |
| one rule for both classes together | composite | `nameA_halts`, `closure_larger` |
| ε-step and pointer clauses in the joint recursion | joint | `covered13_extends` |
| names for ε_γ, ω^ω < γ < C | sym | `nameC_total` |
| ε-words with letters ≥ C; interior pointers over longer words; described position and coefficient | sym | `Syn.reads` |
| interior pointers other than the smallest | gen, tree | `Moves.ptr`, `Moves.cut` |
| mixed rows as parts of other rows; parts above the base | mix | `every_row` |
| pointer rows as pieces of words | ptr | `every_row`, extended |
| nested pointers; depth ≥ 3; words between closings; a second row to the cut | ptr, deep, over, nest, high, cut | `Moves.nest`, `Moves.high`, `Moves.cut`, `Moves.rep` |
| other rows between rows to the cut | repeat | `Moves.same`, `Moves.every` (law) |
| the rewritten word always has an amount | same (`Norm`) | `plain_amount` |

### Still open

| point | note | state |
|---|---|---|
| prime tapes that reach a transient call and are not described | sym, gen, joint | open (`translator_restZ`) |
| rank-preserving removal of deletion rows inside a tape | increment 4 | open; Dot's claim reports plain erasure refuted, inbox |
| ω-pointers over unstable or non-isolated bodies (`T1`; rank of `mstar`) | increment 4, joint, sym, gen | open here; inbox: Dot reports the isolated unstable case and a class of non-isolated bodies; low cuts open, Dot's crossing-omega claim active |
| "every deletion-free valid tape starting with the stem is a chain-walk endpoint" | increment 4 | open, not attempted |
| pointers at rows inside a step that are no cut between pieces | increment 4 | open |
| reading segments inside words; bases and segments outside every grammar | increment 4 | open |
| uninscribed steps of stage ≥ 1 | gen | inbox: Gemini reports a rank law and names; reader claimed by Gemini |
| parts or letters without an expression value | gen, tree | inbox: Gemini reports one part ≥ C; both parts below C open |
| letters of rank ≥ C over a word (law `Pass.over`, no digit in the language) | over | open |
| rows to intermediate starts: constructor and raw-tape reader | repeat, same | open; claimed by Gemini |
| rows alternating between two cuts; a different cut inside marked, `ovr`, `inn` words | cut, same | open; the claim `other-cuts` was released without a result and is marked not to be resumed by the Claude lane |
| a bound on the leaf budget, so on reader time | gen, mix, tree, ptr, deep, high, cut, same | open; claimed (`leaf-budget`) |
| fuel bounds | walk, digits, composite, joint | open for the translators; inbox: Gemini reports bounds for the navigators, `endpointE` and `qiNormalizeC` |
| is the canonical tape in the class? | write, same | open; claimed (`canonical-in-class`) |
| words in base, parts and letters without `ptr`, `nst`, `hi` | same (`Plain`) | open; claimed twice (`plain-everywhere`, Gemini's `all-plain`) |
| shortest among all tapes of a rank | same (`Short`) | open |
| is `mixE`, or any mixed row, outside the earlier class? | mix, tree | open; a failed run at budget 20 only |
| normal form for names that end at arbitrary tapes; equal digit walks at one root | walk 3, digits | open |
| `Compose.nameC` at bases other than ε | composite | open |
| kernel-checked runs of `allWS` and of the joint translator | walk 5, joint | open |
| members of `ReaderClosing`, `IndexClosing` | limit 8 | open, no longer needed over Mixed-recognized bases |

## (d) Proposed shorter row

501 words by `wc -w`; every module cited in the present row is covered by a name or a `*` pattern, except Codex's `Window`, `Indices`, `Feedback` and `Origin`, which the increment entry uses.
The [computation] results and the step counts are left to the lane notes.

