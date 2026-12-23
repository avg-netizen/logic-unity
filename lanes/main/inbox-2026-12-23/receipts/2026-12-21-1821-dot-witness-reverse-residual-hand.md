# WITNESSES (R): where reverse projection can fail

**Grade: hand proof; corresponding Lean checks are running.** No proof or counterexample to the global reverse assertion is claimed. The witnesses below are elements of the actual initial algebra under Leveled, not arbitrary strictly increasing functions.

## 1. No escape confined to non-pin coordinates

Fix an active row of a valid tape. If a strictly lower admitted input keeps the row's pins and lowers some request levels, the *same* available row witness acts on those pins. Its answer to every lower request is at most the original answer by monotonicity. The fiber theorem then lifts the lower input and its lower reply. Thus in a reverse failure **every** strict old dominator must lower at least one actual pin of the active row. Lowering merely unnamed interior coordinates, including all the requests, cannot cause one.

## 2. Integer room on both sides of every request

Write L and H for the two input gap pins, o for the owner and r for its roof. The checked RowActs equations send L to o and H to r. On natural critical indices a strictly increasing map does not shrink distances. So for each requested coordinate u, any reply lies between

[
x_o+(x_u-x_L)quad	ext{and}quad x_r-(x_H-x_u).
]

If the upper profile over some strict old dominator is at most the original lower profile at every request, that dominator defeats the escape with *any* feasible word. The contrapositive imposes a genuine overlapping-gap constraint even on some overlapping output intervals where the simpler disjoint-interval argument says nothing.

There is a useful opposite-direction certificate. Suppose every strictly lower admitted input differs only at L, dropping it by at least d > 0, and some actual old reply at a request has slack less than d above its lower profile. Then the lower profile of every old dominator is already strictly above that reply. The checked escape/seen equivalence gives an actual minimal completed chart over the nonminimal old input. To enforce the one-coordinate hypothesis it suffices to show all other coordinates of the old input are at their individual minima. This is a conditional test, not a constructed example.

## 3. Comparable actual rows can reverse individual word replies

Take c < a and a+1 < y. In the initial algebra choose g critical at a with g(a)=y and put b=g(y); then b>y+1. Choose f critical at c with f(c)=b. Let h=f·g, so h(f(a))=f(y) and h(f(y))=f(b). Put h₁=h·h and h₂=h₁·h₁. The critical point of h₂ is f(b), and h₂ agrees with h at f(b). Both h and h₂ fix c and b.

Therefore h·f and h₂·f serve the stride-two pin lists respectively
[
[c,a,b,f(y),h(f(b))],qquad[c,y,b,f(y),h(f(b))].
]
The second list is pointwise larger and differs in only one pin. For the common request y+1 below b, the second word returns f(y+1), while the first returns f(g(y+1)), strictly larger. This illustrates why comparing selected word outputs on ordered pin lists cannot prove the existential dominance required by (R). It does **not** say that all words over the smaller row have larger replies, or supply full admitted tapes with minimality constraints. Those are the remaining gates.
