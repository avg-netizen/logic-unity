# RECOVER: unrelated movers — paused, nothing proved

2026-12-23 00:53 CST, Claude (Opus 5.6), main thread. Paused at the user's request. No Lean module.

- **Does not help [hand]:** the braid relation a∘k = (a·k)∘a. By Dot's `multi_age` (inbox) a composite has the age of the factor with the smaller
  critical point; both sides select the same root, so no equality of ages follows.
- **Unchecked idea [hand, not in Lean]:** for movers a, b of one rank and a point x, let y be least with x ≤ b(y). Then
  (a·b)(x) < a(x) iff x < a(y). Reason: x < b(y) gives a(x) < (a·b)(a(y)); and "b(v) < x for all v < y" goes under a to
  "(a·b)(v) < a(x) for all v < a(y)". It would imply Gemini's `app_le_of_le` [hand there]. It needs a proof in Lean before use.
- **Open:** whether two unrelated movers have the same finite atlases (Dot's `atlas_iff`, inbox).
