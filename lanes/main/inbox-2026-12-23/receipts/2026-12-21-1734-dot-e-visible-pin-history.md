# E: cap normalization and cofinal histories with bounded visible pin width

**Grade: hand proof.** These are reductions under the existing quiet-obstruction and marked-reply hypotheses, not a decision of (S_E=C_E). Lean checks on the corresponding scratch work are pending; this memo does not deliver unchecked Lean modules or claim kernel results. No numerical Carlson/Wilken values are used.

## 1. Fix the cap at the immediate successor of the horizon

Let a bad capped window have root (r), exact horizon (h), and cap (c). It remains bad at every smaller visible cap (j) with (h<jle c); in particular at the immediate successor of (h). The ancestor, outside, before-cut and seed fields restrict; the seed cut itself is at most (h).

For shield failure, assume a (j)-shield. Its stops are unchanged. The only additional row to fix at cap (c) has (rle x_ile h<jle y_i<c). Put (v=x_i), (j'=y_i), and use its stop at roof (y_n). If the row were not fixed through (d), the rising-reply lemma would produce (d<f(d)le r) reaching (x_i), with (f(y_i)=x_i). Enrich the stop support with (d,r,r^+,y_i); all are below the roof. This transports the actual short (d)-pin at (r) to one based at (f(d)) with target (f(r)<x_ile h<c). If (f(d)=r), the capped anchor forbids that pin. Otherwise the capped prior at (f(d)) forbids it, since lowering (f(d)) 's reach to (x_i) gives reach to (r). The original `CappedOutside` now contradicts the fixed-through crossing. Thus a shield at (j) extends to one at (c). The same shield extension applies at the distinguished nonordinary plateau if its separate exact-lift test is included.

## 2. A cofinal set of exceptional ancestors need not have a bounded floor

For pin width (m) below a visible cap, count distinct strict direct-pin targets with their roofs also at or below the cap. Suppose every strict reaching ancestor of a new limit (a) is either ordinary under cap (c) or has visible width at most (m); neither the number nor the locations of exceptional ancestors are restricted. If (ale c), the new limit has **global** width at most (m+1): reflect any family of (m+2) pins along its largest target, carrying the other (m+1) pins to a single strictly earlier root (b) that reaches (a). Their roofs are at most (a), so an ordinary (b) contradicts even one of them and an exceptional (b) contradicts the local width bound.

Now use the cofinal older (d)-motions. At any roof above (a), a finite support carrying (m+2) such short pins rejects exact landing at (a), by the global bound just proved. For a marked row with (ale x_i<y_i), (x_i<c), an available stop at (a) and a candidate rising reply, include (y_i) and (m+1) older short pins entirely below it. Restrict the *same* reply to the part of the support below (y_i). Its image is bounded by (f(y_i)=x_i<c), so all (m+1) transported roofs are visible. A proper earlier landing (b<a) reaches (a) by lowering its reach to (x_i); neither the ordinary nor the width-bounded alternative allows that family. The separate support excludes exact landing at (a). Consequently the stopped row is fixed through (d), without pretending historical exceptional roots are ordinary.

## 3. Boundary of this result

The conclusion is not that width stays bounded by one across restarts. It allows the bound to grow at a new limit. In particular it does not handle cofinal histories with *unbounded* visible width or supply the missing stops, source rows at every limit, or an unconditional post-pin shield.

A separate before-cut splice is immediate once the literal band and a subsequent capped pocket are both protected: for old coordinates below (a) use the inherited before-cut law, for (ale x_ile k) use fixed rows through the literal roof (k), and for (k<x_i<s) use the capped pocket at (s). This preserves the actual marked-row field without treating a literal pinned roof as ordinary.
