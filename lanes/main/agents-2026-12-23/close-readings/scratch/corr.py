R='/home/other/storage/projects/palace2/projects/logic-unity/'
G='lanes/main/agents-2026-12-23/'
C=[
("ROADMAP.md","(`gen_parts`, Lean in the second reader's scratch)","(`gen_parts`) [both Lean, `RoadCrossRootMainBenchNrpGen`, not audited]"),
("ROADMAP.md","(`tower_names`, `tower_all`, `tower_cmp`) [Lean, not audited, N:exponent-lift]. So this line gives known notations; no further level of this kind is started. Calculi of another form are not covered.",
 "(`tower_names`, `tower_all`, `tower_cmp`) [Lean, second reader N:close-readings; N:exponent-lift]. So this step, repeated from order alone, gives the known notations below ε₀ and nothing else; no further level of this kind is started. This is no bound for order and movers in general. The step accepts any such calculus as its start, and the interface alone bounds nothing: with constants there is a calculus with a ceiling above ρ for every infinite ρ whose points a program can list without repetition and compare (`any_ceiling`) [Lean, `RoadCrossRootMainBenchElfCst`, not audited]. Not covered: other starts, closed sets of another form, named maps."),
("ROADMAP.md","(`PlainMeas.two_kappas`) [Lean, plain statements read by the main thread, not audited, N:low-all, N:close-a]. Final state on one page: N:close-a, section 6.",
 "(`PlainMeas.two_kappas`) [Lean, second reader N:close-readings; N:low-all, N:close-a]. Final state on one page: N:close-a, section 6, with two corrections in N:close-readings."),
("ROADMAP.md","answered for all limits δ; proposed for closing on 24 December, after a second reading of `RoadCrossRootMainPlainLal` and `RoadCrossRootMainPlainCla`",
 "closed as answered on 24 December, second reading N:close-readings. Answered: iterates along θ for all limits δ, if they are well-founded; two given measures at lengths from κ⁺ of L[U], κ′⁺ of L[U′] on. Not answered: shorter lengths, except in the cases named in the list"),
("ROADMAP.md","holds if κ′ has a normal measure on all subsets (`short_to_measure`) [Lean, not audited, N:close-a]; open for other κ < κ′,",
 "holds for κ < κ′ if δ is a limit, δ′ ≥ κ′⁺ of L[U′], κ′ has a normal measure on all subsets and the iterate of length κ′ is well-founded (`short_to_measure`) [Lean, second reader N:close-readings; N:close-a]; open for other κ < κ′,"),
("ROADMAP.md","(`large_part`) [Lean, not audited]; open in general (N:close-a);","(`large_part`) [Lean, second reader N:close-readings]; open in general (N:close-a);"),
("ROADMAP.md","For a normal measure on all subsets of κ it is proved (`wf_measure`) [Lean].",
 "For a normal measure on all subsets of κ it is proved (`wf_measure`) [Lean], and for V normal on κ at a limit δ ≥ κ⁺ of L[V], along all well-orders (`wf_long`) [Lean, `RoadCrossRootMainPlainLong`, not audited]."),
("ROADMAP-DETAILS.md","whose own additions are Lean in scratch only;","whose own additions are in `RoadCrossRootMainBenchNrpGen`, not audited;"),
("ROADMAP-DETAILS.md","S is closed if it is empty or contains 0, is closed for `mrp`,","a finite S is closed if it is empty or contains 0, is closed for `mrp`,"),
("ROADMAP-DETAILS.md","So the line gives no more than a known notation. Not covered: calculi from movers that are not of this form, named maps. That each stage is defined from movers and order is [hand] [Lean, not audited; `lanes/main/agents-2026-12-23/exponent-lift/NOTE.md`].",
 "So the step, repeated from order alone, gives no more than a known notation. This says nothing about other starts, and `Cal` does not ask that a calculus is defined from order or movers: if a program can list the ordinals below ρ without repetition and compare them, there is a `Cal (ω + ρ + ω)` in which all points below ω + ρ are constants (`any_ceiling`; with ρ = ε₀ the step goes on above ε₀, `above_eps`) [Lean, `RoadCrossRootMainBenchElfCst`, not audited]. Its names are those of the given list, so nothing is gained by it; it shows only that the bound ε₀ comes from the start, not from the interface. Not covered: other starts, calculi from movers that are not of this form, named maps. That each stage is defined from movers and order is [hand] [Lean, second reader: `lanes/main/agents-2026-12-23/close-readings/NOTE.md`; `lanes/main/agents-2026-12-23/exponent-lift/NOTE.md`]."),
("ROADMAP-DETAILS.md","[Lean, plain statements in `RoadCrossRootMainPlainLal`, read by the main thread, not audited; `lanes/main/agents-2026-12-23/low-all/NOTE.md`]",
 "[Lean, plain statements in `RoadCrossRootMainPlainLal`, second reader: `lanes/main/agents-2026-12-23/close-readings/NOTE.md`; `lanes/main/agents-2026-12-23/low-all/NOTE.md`]"),
("ROADMAP-DETAILS.md","[Lean, not audited; `lanes/main/agents-2026-12-23/close-a/NOTE.md`, with a table of all of part (a)]",
 "[Lean, second reader: `lanes/main/agents-2026-12-23/close-readings/NOTE.md`; `lanes/main/agents-2026-12-23/close-a/NOTE.md`, with a table of all of part (a)]"),
(G+"close-a/NOTE.md","or lengths ≥ κ⁺ of L[V] (part of `two_kappas`). Otherwise a hypothesis | `limit_iterates_wf`, `two_kappas`",
 "or V normal at a limit δ ≥ κ⁺ of L[V]. Otherwise a hypothesis | `limit_iterates_wf`, `wf_long`"),
(G+"close-a/NOTE.md","agrees with V iff κ⁺ of L[V'] is at most d; below it there is disagreement",
 "agrees with V iff κ⁺ of L[V'] is at most d; for each e < κ⁺ of L[V] some small level longer than e disagrees with V (it is not stated that its length is below κ⁺ of L[V])"),
]
if __name__=="__main__":
    for f,o,n in C: print(f, open(R+f).read().count(o), n.count('|')-o.count('|'))
