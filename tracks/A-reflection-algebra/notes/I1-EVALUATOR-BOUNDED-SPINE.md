# General I-1: a numeric computation bounds all smaller literal openings

This is an unconditional Lean theorem **about a successful partial
computation**, not unconditional totality of that computation or of rank.
It connects the G37 audit of Qi's evaluator to the permanently ranked
first-bad frames of the direct program.

## One computation controls prefixes and inputs

Let P be a valid complete tape. If Qi's numeric evaluator finishes on
(P,n), then it finishes on every valid-length prefix Q at every
0 < m <= n. The resulting value is no larger and is strictly smaller
if m < n. This is proved for the partial evaluator alone:

- A successful value is strictly larger than its input, by induction
  on the numeric computation, including the changing successor inputs.
- With a proper prefix, every raw child retains the requested prefix.
  At a successor, use the **first** deletion call, whose input is still
  n, and bound its value by that of the remaining increasing trace.
- At a limit with Q=P, the small input selects E(m), literally a prefix
  of E(n). The induction compares the different tapes, not merely the
  same tape on smaller inputs.
- With Q=P at a successor, compare the two traces for the first 2^m
  steps. The larger computation has at least that many steps, and
  strictly more when m<n.

The result is `Computes.prefix_input_down`. In particular the domain
on positive inputs for a complete tape has no holes, and its successful
values are strictly monotone. This does not assume a rank exists or even
that all inputs have successful runs.

## Same budget, arbitrary smaller choices

The finite-depth Lean evaluator tracks the same property without
increasing the depth budget. If depth k+1 succeeds on (P,m), choose
**any** literal child at a nonlimit or any actual E(i) with 1 <= i <= m
at a limit, then retain any prefix of length at least two. Evaluation
of that retained tape on input m succeeds at depth k. All such
projected cuts are therefore accessible. Neither the length of the
child nor its first-bad prefix needs to be bounded.

## A necessary feature of the deterministic bad spine

Suppose we had total numeric computation on all valid tapes, but
general I-1 still failed. Then along any of the permanently framed
first-bad spines, after every index and for every m>0 there is an
**unranked limit tape all of whose first m literal children are ranked**.
If every later projected bad move admitted a choice at most m, they
would give an infinite path in the accessible relation just proved.
Unary steps cannot fail that cap. At a limit whose bad move does not
admit such a choice, any unranked child of index at most m would expose
the same unique first-bad prefix, contradicting the failed cap.

Thus a counterexample cannot survive solely by minor changes in
local M guards or by an arbitrary choice to make E indices large.
Its least needed E openings would have to keep escaping every bound,
even though all early approximants at each such stage are ranked.
The result does **not** show this situation is impossible, prove the
converse from numeric totality to I-1, or relate Qi f to Laver F.
