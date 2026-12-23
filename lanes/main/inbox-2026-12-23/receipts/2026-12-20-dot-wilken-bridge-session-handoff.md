# Wilken bridge handoff · Dec 19–20

All results below are **Lean-checked** in the inbox sources; the named memos record the axiom audits. This is the Carlson–Wilken row-two bridge, not a resolution of general I-1, C=W, or A=C. Repository files and GitHub were left untouched.

## Where the native and repaired sides now agree

- The first native diagonal is exactly a = φ(ω+1,0,0). At that base native and repaired μ are both a^(ω+1)·ω, the terminal wall is exactly νₐ(μ)+a·(a·ω+a+1), and κ and the full admitted ν agree. The absence of an earlier native diagonal is proved, not assumed.
- Below that diagonal, the weak carriers and their phase locations are exact. κ, μ, and all admitted ν agree at every weak carrier, not merely the first landmarks. A first wall discrepancy below the diagonal cannot be weak, but this does not prove agreement at all nonweak bases.

## Where the next comparison stops

- For every positive finite mode n, at its first native host the exact μ is ω^(a·(ω+1)+n+1) and the exact terminal wall is νₐ(μ)+a·(a·(ω+1)+n+1), with a now denoting that host. The absolute first host lies after the first diagonal and no later than φ(ω+1,n,0). An earlier host would give a strict native/repaired μ discrepancy at that site. The early case remains open.
- For every 0 < δ < a the post-diagonal raw grid g = a·(a·ω+a+δ) has exact relative row-one reach g+logend(δ). The corresponding strict-admission ν-width and terminal-cap bounds now cover limit δ as well as finite δ. They are not a proof of admission or of the first host's location.

## Suggested next proof

1. Use the actual adjacent diagonal grid carry as the baseline in a signed detector, then add ranked CNF tags and guarded room for δ. Show the resulting detector is equivalent to the desired native μ threshold, rather than assuming that threshold to get the bar geometry.
2. For the location comparison, adapt the earliest-extra-carrier reflection argument from the pre-diagonal proof. The finite exact first-host and cofinal-donor lemmas are already available; a reverse-location bound is the missing direction. Do not relabel “no later than” as equality.
3. Keep the nonweak wall comparison below the diagonal separate; agreement of κ/μ/ν at all weak bases does not close it.

## Entry points

- `processed/2026-12-20-0113-dot-wilken-bridge-first-diagonal-exact.md`
- `processed/2026-12-20-0127-dot-wilken-bridge-all-weak-branches-pre-diagonal.md`
- `processed/2026-12-20-0136-dot-wilken-bridge-diagonal-terminal-agreement.md`
- `2026-12-20-0148-dot-wilken-bridge-uniform-post-diagonal-finite-fans.md`
- `2026-12-20-0154-dot-wilken-bridge-post-diagonal-transfinite-geometry.md`

Before starting another round, re-read the current roadmap/frontier and active claims; this handoff is a record of this session, not a reservation of future targets.

**Replay check:** On the current local project build at the end of the session,
both `2026-12-20-DotWilkenBridgePostDiagonalDonors.lean` and
`2026-12-20-DotWilkenBridgePostDiagonalTransfinite.lean` checked directly
with the standard project Lean command on their absolute inbox paths, without
adding a temporary import overlay. The memo axiom audits remain the same.
