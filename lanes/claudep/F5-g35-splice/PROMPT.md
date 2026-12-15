# F5: G35 — a coherent limit splice, or a no-go in the checked region

Read `lanes/claudep/RULES.md` first and follow it. Fresh session on a small API balance: read only what you need, stop at the halting condition. Lean only in NEW files `lean/LogicUnity/CrossRepo/G35Splice*.lean`; report to `lanes/claudep/F5-g35-splice/REPORT.md`. Edit no existing file. Build only your own modules (from `lean/`, under `timeout`).

## Read first (only these, plus lemmas you need)
- `I1-G35-LIMIT-SPLICE.md` (root; paper): a coherent family fixing below a and sending a to the same b can have disjoint source caps; at a limit the new cap can be the shared pin only when sup e_i = b; the exact requirement is elementarity between the EXPANDED open diagrams (ordinary rows plus S^e_k(x̄) ⟺ Fact [x̄, e] 1); pure-order positive control on [0, ρ·2], ρ = ω^ω.
- `I1-G35-CLIPPING-BARRIER.md`, `I1-G35-UNMASKED-OVERLAP.md`, `I1-G35-LOCAL-ROOFS.md` (root), and the G35 definition in `I1-PROGRAMME.md` (grep "G35").
- Dot's handoff: `/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/processed/2026-12-15-dot-arc1-g35-closeout.md` (Arc 2 section): no odd suitable row at the first moving roof; CriticalClip; cross-role incidence cannot be created by deletions/shared injective collapse or separate collapses of nested retained carriers; exact closed-hull condensation preserves and reflects suitable facts; "the next useful attack is a genuinely coherent limit splice preserving the expanded cap type".
- The checked native region: `ReflectionTwoScaleExact.exact_two_scale` (every native row classified through ω^(ω·3)) and its supporting modules (grep `ReflectionTwoScale`, `ReflectionPureTailChart`, `CountableNativeCuts`, `RightClosedCells`); see `I1-FRONTIER.md` "Canonical native core".

## Task
Inside the region where the native canonical diagram is classified in Lean (below ω^(ω·3)), decide whether a coherent limit splice exists: a family of maps whose union, at a new limit cap e = sup e_i, is elementary between the expanded open diagrams and yields a G35 overlap (shared pin / suitable fact) — or prove a no-go there. Use the exact classification to compute the S^e_k relations at the candidate limit caps (θ·2, θ·3, … in the notes' notation) and compare expanded types.

## Halting
Stop at (a) a Lean-checked native overlap at a stated limit cap, (b) a Lean-checked no-go for coherent limit splices throughout the classified region (state the exact class of families excluded), or (c) a precise statement of the one expanded-type comparison that decides it, with everything before it checked. Integrity: no `sorry`, no `native_decide` on universal claims, standard axioms; `#print axioms` for main theorems at the end of each file. Grade every claim Lean / paper / conjecture. Do not touch `App*` modules (other agents). REPORT.md: statements, results, build status, axioms, single next step. Final message: five-line summary.
