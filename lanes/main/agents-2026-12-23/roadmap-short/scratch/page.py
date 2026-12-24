"""page.py: the edits of stage-3/EXPOSITION.md and STATE.md, each at exactly one place"""
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/stage-3/'
def run(f,E):
    s=open(R+f).read()
    for a,b in E:
        assert s.count(a)==1,(s.count(a),a[:80]);s=s.replace(a,b)
    open(R+f,'w').write(s);print(f,len(s.split()),'words')
run('EXPOSITION.md',[
("Then (X, ∈, V) is isomorphic to a level L_d[V] with κ < d ≤ δ, for the same V [`PlainMeas.condensation`]. Here V may be any family of subsets of κ.",
 "Then (X, ∈, V) is isomorphic to a level L_d[V] with κ < d ≤ δ, for the same V [`PlainMeas.condensation`]. Here V may be any family of subsets of κ. If V is normal at δ and ω·δ = δ, any X with such witnesses is isomorphic to a level L_d[V′], V′ normal at d on some κ′ ≤ κ [`condensation_normal`†]; V′ is V there if κ ⊆ X, not if κ′ < κ [`Low.same_iff`†]."),
("for κ ≤ κ′ and levels at large regular cardinals, some iterate of the first structure sends κ to κ′ and has there the same measure as the second, on the common sets [`two_ordinals`].",
 "for κ ≤ κ′ and levels at large regular cardinals, some iterate of the first structure sends κ to κ′ and has there the same measure as the second, on the common sets [`two_ordinals`]. For uncountable cardinals κ, κ′ lengths δ = ω·δ ≥ κ⁺ and δ′ = ω·δ′ ≥ κ′⁺ are enough [`level_two_plus`†]; for shorter δ′ it can fail [`short_fails`†].\n\nThe first theorem in each of these three points holds for all δ > κ with ω·δ = δ [`Cld.ultrapower_level`†, `Cld.ultrapower_theta`†, `Cld.compare_theta`†]."),
("They preserve all formulas if δ is an uncountable cardinal whose cofinality is not that of κ [`maps_elementary_card`]; for a cardinal with the same cofinality the question is open.",
 "They preserve all formulas if δ is an uncountable cardinal whose cofinality is not that of κ [`maps_elementary_card`]. For cardinals δ > κ of the same cofinality this can fail: at each ℵ_{α+κ}, α ≥ κ, if V is normal at all levels and every set is in some L_d[V] [`inner_fails`]. It holds if no L_d[V] contains a nondecreasing unbounded function κ → δ [`reg_los`]."),
("it agrees with U on common sets iff κ⁺ of L[W] is at most d [`agree_exact`].",
 "it agrees with U on common sets iff κ⁺ of L[W] is at most d [`agree_exact`]. If μ has cofinality ω, some small level of length μ disagrees with U [`disagree_at_plus`†]; uncountable cofinality, μ < κ⁺, is open."),
("| Order and moving maps | passes [`closedMovers_passes`] | no [`closedMovers_not_types`] | not examined |",
 "| Order and moving maps | passes [`closedMovers_passes`] | no [`closedMovers_not_types`] | yes [`closedMovers_few`†] |\n| Order, relations defined from moving maps, **closed sets** | passes [`mrp_passes`†] | no [`mrp_not_types`†] | yes [`mrp_few`†] |"),
("this is close to restating the demand.\n",
 "this is close to restating the demand.\n- For all patterns, one program lists the minimal copies along any infinite ordinal, given by a code [`movers_uniform`]; the search is too large to run.\n- Maps into longer orders give a closure: for x < y add the first point to which x cannot move while y stays. The finite closed sets have a representation theorem [`mrp_rep`†]. Their patterns decide which maps exist [`moves_pattern`†] but do not contain them.\n"),
("`lanes/main/agents-2026-12-23/audit-bound/scratch/`. Where two","`lanes/main/agents-2026-12-23/roadmap-short/scratch/`. Where two"),
("3. **Moving maps:** they are treated for the order alone.","3. **Moving maps:** they are treated for the order alone, without strength bounds."),
("without the hypothesis on Łoś's theorem; elementary maps when δ and κ have the same cofinality; an example","without the hypothesis on Łoś's theorem; limits δ with ω·δ ≠ δ; an example"),
])
run('STATE.md',[
("- Closed δ that are not ample: `not_ample`, `same_sets_iff`, `exists_flip`.",
 "- At cardinals δ > κ (`CoitCrd*`, second reader for the statements `audit-front`): Łoś fails iff L_{δ+1}[V] has a nondecreasing unbounded function κ → δ (`next_iff`); it fails at ℵ_{α+κ} if L_δ[V] is correct about cardinals (`aleph_fails`, `inner_fails`), holds if no level has such a function (`reg_los`); after the first step the maps are elementary (`one_step`, M_1 well-founded). `sing_los`: it can hold at cofinality cof κ, below a regular limit cardinal.\n- Closed δ that are not ample: `not_ample`, `same_sets_iff`, `exists_flip`.\n- All δ > κ with ω·δ = δ (`CoitCld*`, namespace `Dir.Cld`, *not audited*; well-founded iterates are a hypothesis): `ultrapower_level`, `ultrapower_theta`, `compare_theta`, `stage_add`, `stage_compare`, `agree`, `agree_club`; closed lengths for closed δ: `level_closed`, `theta_closed`.\n- Collapses and two critical points for these δ (`CoitLow*`, *not audited*): `condensation_low`, `condensation_normal`, `same_iff`; `level_two_plus` (κ ≤ κ′ closed, lengths from κ⁺ of L[V], κ′⁺ of L[V′] on); `short_fails`; the images of κ do not depend on the length from κ⁺ of L[V] on (`kp_same`)."),
("the two definitions of κ⁺ of L[V] agree (`Mny.plus_same`);","the two definitions of κ⁺ of L[V] agree (`Mny.plus_same`); at length exactly μ = κ⁺ of L[U] (`CoitGap*`, *not audited*): `disagree_at_plus` (μ of cofinality ω), `cut_exact`, `wf_cut`;"),
("`prd_passes`, `closedMovers_passes`. `lab`","`prd_passes`, `closedMovers_passes`, `mrp_passes`. `lab`"),
("- Moving maps: `one_mover`, `not_along_nat`, `minCopies_iff`, `fill`; with sums,",
 "- Moving maps: `one_mover`, `not_along_nat`, `minCopies_iff`, `fill`; all patterns, along every infinite ordinal (`BenchMfr*`, second reader `audit-front`): `movers_front_all`, `movers_uniform`, `movers_occ_all`, `same_front`; a closure from the maps alone and its level (`BenchMrp*`, *not audited*): `exists_hull`, `mrp_rep`, `mrp_passes`, `mrp_few`, `mrp_not_types`, `scales_iff`, `moves_pattern`, `min_parts`; on the older level `closedMovers_few`, `old_all`; with sums,"),
("Open: whether some W with well-founded iterates, normal at a length d ≥ κ⁺ of L[U], disagrees with the normal measure U on all subsets (`agree_exact`: then d < κ⁺ of L[W]);",
 "Open: whether some W with well-founded iterates, normal at a length d ≥ μ = κ⁺ of L[U], disagrees with the normal measure U on all subsets, when μ < κ⁺ has uncountable cofinality (yes for cofinality ω, `disagree_at_plus`);"),
("elementary maps for cardinals δ with cof δ = cof κ; an example not taken","a criterion for elementary maps at cardinals δ that are the δ-th cardinal of L_δ[V]; an example not taken"),
("- Occurrence and minimal copies for patterns with sums and moving maps;",
 "- Limits δ with ω·δ ≠ δ; a short first level against a long second one; two short levels on κ < κ′ that are not stages of the same V at some lengths; V and V′ for a collapse with κ′ = κ, κ not a subset of the part, d < κ⁺ of L[V′].\n- For `mrp` and `mmp` (maps in the patterns, `mover-maps`, *not audited*): strength bounds, use in a proof, a program for diagrams with forbidden maps; whether a level counts as one with moving maps if the maps carry no information of their own (question to the user).\n- Occurrence and minimal copies for patterns with sums and moving maps;"),
])
