# tower-rule: a rule on finite diagrams for the action that moves pairs in the relation R₂

23 December 2026. Modules `RoadCrossRootMainTrackTwr{Height,Rule,Action,Program}.lean`, namespace `MainTrack.Twr`. Everything below is [Lean] unless marked. 91 theorems, axioms at most propext, Classical.choice, Quot.sound.

**Answer.** There is a rule, for the action `towered` itself, for every n, with a program. The action is least among all strictly increasing maps with its values on the marks. All laws hold except "every name becomes a mark".

## What is weak or missing

- The program takes a diagram, not an arbitrary name. Every ordinal that some h moves is a value of a diagram (`code_value`), but this is an existence statement: no program is given that finds the diagram of a given pointed pattern. That would need the least copy of the pattern compared with the marks.
- Names above all marks, and the names below the first mark, stay fixed. The end chain of a diagram stands for "above all marks"; the diagrams do not name the other ordinals there.
- `Plan.run`, `Plan.render`, `Plan.place` and the test `Plan.ok` are Lean functions that compute (two examples by `decide`). `Primrec` is not proved. The test for chains goes through all subsets, so it is slow for large pieces.
- The rule is given for each n separately; n (the length of the chains) is fixed beforehand.
- No rule is given for the fourth action (`rising`).
- No link between words and patterns: the rule and the relations are proved for every strictly increasing h; words enter only as examples of such h.
- `Limit.Exact` and critical names were not touched.

## The step that was missing

The rule for chains in the relation R₁ uses pieces without two different points in the relation R₂, because their least copies are exactly the ones below the first mark. For the action `towered n` the first mark is `block n`, the least ordinal ≤₁ `tip n`, and `tip n` is the least ordinal that ends a chain of n+2 points in the relation R₂.

- `low_iff (n) (P : Str ℚ) (pat : P.IsPattern)`, g the least copy of P: **all values of g lie below `block n` iff P has no chain of n+2 points in the relation R₂.** So the class of pieces is given without ordinals.
- `low_cover`: such a pattern, over any linear order, is covered below `block n` above each bound ξ < `block n`.
- `cover_context` is the induction behind it: c₀ < … < c_h, pairwise in the relation R₂; a finite set T of points of a pattern, with labels l ≤ r that do not increase along r₁, and l(y) + (size of a chain) ≤ h for each chain in T and y in it. Then T is covered between ξ and c_r, for each ξ < c_r, so that the image of p is ≥₂ c_i for i < l(p). The first point of a tree goes to c_s (s its label), the rest between c_s and c_{s+1}; then it is reflected down by c_s ≤₁ c_{s+1}, and goes up to c_r by the second clause of R₂.

## The rule

- `Piece n`: a finite pattern over ℚ without a chain of n+2 points in the relation R₂. `Tower n X`: a piece `low` and a piece for each x in the linear order X.
- `Tower.map e` (e an order embedding X → Y): the piece of x goes to e(x), new marks get the empty piece. A functor (`map_id`, `map_comp`).
- `pict D S` (S a finite set of marks): the finite pattern of the diagram. Points: `low`; for each x in S the mark x and its piece; a chain of n+2 points at the end. R₁: inside each piece; mark to every later point; inside the end chain. R₂: inside each piece; inside the end chain; nothing else.
- `pict_isPattern`: a pattern for every X, S, D, with a copy below C. `rel_map`: the rule preserves and reflects both relations. `new_spots`: the new points are the marks outside the range of e.
- `tower_rule (h : ℕ ↪o ℕ) (D : Tower n ℕ)`, h j < l for j < k: the patterns on the marks 0, …, k−1 and 0, …, l−1 have `val id` as least copy, and the value of each moved point is `shove n h` of its old value.
- With `towered_act` and `towered_skip` (`TwoMove`) this is the action on names: the word c acts by `shove n (point H c)`, the omission of i by `shove n (slot H i)`.
- `moved_value`, `block_value`, `low_value`: every ordinal moved by some h, every ordinal in the block of a mark, and every ordinal below `block n` is a value.
- `pair_moves`: for n > 0 and h k ≠ k, the pair 0 ≤₂ 1 behind mark k goes to a pair in the relation R₂, and both points get larger values.

For n = 0 the pieces have no two different points in the relation R₂, as in the rule for chains in R₁; that the two actions agree is not claimed.

## The program

`Plan`: a code for `low` and a list of codes, one for each mark; a code is a number of points and two lists of pairs. `Plan.run hs l` takes the list hs of the new numbers of the marks and the new number l of marks.

`Plan.program`: C passes the test `ok n`, h : ℕ ↪o ℕ, h k < l for all marks k of C. Then the output passes the test; the codes of both patterns are patterns with `copy` as least copy; and `place` (the new number of each point) preserves the order, preserves and reflects both relations, and the value of each point moves by `shove n h`.

## Least, and the laws

- `shove_least`: g : Ordinal → Ordinal strictly increasing, g(post n k) = post n (h k) for all k. Then `shove n h x` ≤ g x for all x. No relation has to be preserved by g, and h is arbitrary. This is the form of `slide_least`.
- `tower_laws`, for every n: the laws of `Frame` hold (all of `Laws` except "every name becomes a mark", and arrows of words respect the order), and `Least`. **"Every name becomes a mark" fails**: only the marks themselves become marks (`towered_reached`), and there is a name that never becomes one although the omission of 0 moves it. So `Laws` fails.

## Suggested text (not entered)

ROADMAP, row TRACK A, instead of "no rule on finite diagrams is given for it [Lean, audit 31]":
> it has a rule on finite diagrams without ordinals, for each length n, with a program (`tower_rule`, `Plan.program`), and is the least increasing map with its values on the marks (`shove_least`); the pieces behind a mark are exactly the patterns without a chain of n+2 points in the relation R₂ (`low_iff`); the program starts from a diagram, not from an arbitrary name [Lean, tower-rule, not audited]

EXPOSITION, section 5, action 3, instead of the last two sentences:
> This action has a rule on finite diagrams that does not mention ordinals [`tower_rule`]: behind each mark stands a finite pattern without a chain of n+2 points in the relation ≤₂, and it moves with the mark. These are exactly the patterns whose least copy lies below the first mark [`low_iff`].

EXPOSITION, section 5, action 4: "no rule on finite diagrams is given here either" becomes "no rule on finite diagrams is given here". Section 6: "for the third or the fourth action" becomes "for the fourth action, or a version of the third over all orders" (the rule and its patterns exist over all linear orders; a family with the laws over all orders is not built).
