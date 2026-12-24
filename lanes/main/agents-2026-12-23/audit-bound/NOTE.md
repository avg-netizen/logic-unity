# Second reading: `agree-bound` and `disagree-many`

23 December. No module and no note of the two lanes was changed. V is a normal measure on κ for all sets and functions, μ is κ⁺ of L[V]. Scratch: `scratch/Bnd.lean` (exit 0, standard axioms), `scratch/corr.py` (each old sentence below occurs exactly once).

## Wrong or too strong
1. **"Then the set on which two levels disagree must depend on both"** (ROADMAP, and the proposal in `disagree-many/NOTE.md`), said of κ⁺ many levels if μ < κ⁺. `FamilyCard` does not give this. What it excludes is one set y_i ∈ L[V] for each i that serves against all later levels; disagreement with V is not needed for that (`family` in `Bnd.lean`).
   A set y_i that depends on i alone and is not in L[V] is not excluded: κ has more than |μ| subsets then. Point 1 of the NOTE says this correctly.
2. **ROADMAP does not say that the levels of `disagree_below` may be longer than μ.** Only length > e is proved. The NOTE says so (point 3). Part of this gap closes: if W and V disagree on a common set at length d, they do so on one at some a < μ, a ≤ d (`low`, [Lean, scratch]).
   [hand] So one can cut L_d[W] at a length d' with max(a, e) < d' < μ and ω^d' = d', and gets small levels with e < d' < μ that disagree with V. Not in Lean: that the iterates of the cut level map into those of L_d[W].
3. Small: "the least ordinal that is not the image of κ under a function" is meant for functions on a part of κ (`MapsOnto` says so); for functions on all of κ > 0 the least one would be 0. "This is the only place where i < μ is used" (`disagree-many/NOTE.md`): the size estimates also use it, but i < κ⁺ is enough there.
   In `agree_own_plus` the hypotheses 0 < d, 0 < d' follow from the others (`agree_own`).

## The questions
1. **The definitions are the usual one.** `plusL` (functions on a part of κ, no condition κ < e) and `IsPlus` (functions on all of κ, ν > κ) are the same ordinal **for every class V and every ordinal κ, without any hypothesis**: `plus_same` in the inner modules, `plus_def` in `Bnd.lean` for the two plain definitions. For infinite κ it is the least cardinal of L[V] above κ; that maps can be composed in L[V] is standard and was not checked in Lean. For finite κ it is κ + 1.
   V is a predicate in the levels, so L[V] is the usual L[A] with A = V. L[W] for a W that is normal only up to d is meant in the same way.
2. **`agree_exact` is right, in both directions.**
   - If κ⁺ of L[W] ≤ d: all subsets of L_κ[W] in L[W] are in L_d[W] (`small_plus`), functions κ → κ included, so W is normal at all lengths (`normal_plus`), and so is V; then uniqueness. W ∌ κ is excluded by normality at d > 0.
   - If they agree at d ≥ μ: the levels up to d are equal (`lev_common`), L_d[V] has all subsets of κ of L[V], so W and V agree at all lengths, and the two κ⁺ are the same, ≤ μ ≤ d.
   - **Few common sets: this case does not occur when they agree.** Agreement on the common sets forces L_a[W] = L_a[V] for all a ≤ d (`agree_levels`, no hypothesis). It is not vacuous either: κ and its final segments are common sets.
   - Condensation: `nx_elm` needs definable witnesses, which come from the well-order of the level with four ordinals as names; one parameter from L_κ[V] is enough by pairing. In `nx_col` V does not change, because V has only subsets of κ and κ is in the part. `onto_col` uses the truth relation of the collapsed level, which is in L[V]. No gap. V need not be a measure, only κ closed, κ ∈ V, V ⊆ P(κ).
   - No condition on |d|, ω^d = d or iterates; for W only normality at d.
3. **`disagree_plus` is right.** The values s_i are defined from the truth relation of one level L_m[V], so the recursion is definable over a higher level and its initial parts are in L[V] (`fn_mem`; the W_i do not enter).
   - `seq_cover`: h ∈ L[V] from a part of κ onto i. Each j < i is in the hull of (⟨s_j⟩, h), then s_j, then a list of s_j, then its rows. This needs i < μ.
   - `seq_step`: a list S and the set P of traces are chosen in the hull by elementarity, with formulas that say what they are (`Lis`, `Ptr`); `ptr_iff` shows that the formula has the intended meaning in L_m[V].
   - `disagree_bound` gives y ∈ L_d[V], d the least long ordinal with P ∈ L_d[V]. `hull_level`: the collapse of the hull is a long level that contains P, so d is at most its length, and subsets of κ do not move. So y ∈ s_i. In the last case of `disagree_bound` (d' ≤ d) y may be missing from L_d'[V]; `first_common` gives another set, which is in both.
   - For i < j: κ \ y_i is in s_i (`ss_compl`) and in V, so it is large in W_j, so y_i is not. No circle: s is fixed before any W_i is chosen.
   - **`FamilyCard`: "exact number" is right for cardinalities.** |ν| ≤ |μ| for each family of length ν, and ν = μ occurs. |μ| is κ or κ⁺. It says nothing on the largest order type ν; the inner `family_card` has any linear order as index set.
4. ROADMAP: apart from the points above, each sentence says what its theorem says. U is a normal measure on all subsets of κ throughout, except in `agree_own_plus`, and ROADMAP does not say there that this is not needed.
5. EXPOSITION, "Small levels": new text, 718 characters (before: 719). It now has |μ| many levels, lengths beyond each e < μ, and the exact condition from μ on. Left out: `not_initial`, `disagree_measure`, `agree_from_plus` (the first part of section 1 has the last one in a stronger form); all are in `STATE.md`.
   No dagger in it: `audit-disagree` read the two older statements, this lane and the main thread the three new ones. The line at the top of the page now names `audit-bound/scratch` for the check files. `STATE.md`: names, audits, two open questions.
   Name check: 104 names, exit 0, at most propext, Classical.choice, Quot.sound (`Names.log`, `Names2.log`). `names.py` had to be told which `map_sigma` is meant, since `closed-delta` has a second one.

## Not checked
- The hand sketch for cofinality ω, and the [hand] remarks under "Next target" in `disagree-many/NOTE.md`.
- Lemmas from older modules were used by their statements only: `condensation`, `inner_one_measure`, `exists_lim`, `closure_ae`, `trace_down`, `rc_of_phi`, `phi_top`, `same_pair`, `exists_wo`, `truth_mem`, `small_part`, `acc_card`, `fam_inacc`. `no_agr_tr`, `plus_full` and `exists_enum` were read more quickly than the rest.
- The build and the kernel replay were not repeated; the scratch files were checked against the official build. The literature was not consulted.

## Corrections
1. `ROADMAP.md`
   - old: Open: κ⁺ many if μ < κ⁺; then the set on which two levels disagree must depend on both.
   - new: Open: κ⁺ many if μ < κ⁺; then the i-th level cannot disagree with all later ones on one set y_i in L[U]; sets y_i outside L[U], and sets that depend on both levels, are not excluded.
2. `ROADMAP.md`
   - old: For each e < μ there are small levels of length > e that disagree with U and with each other (`disagree_below`)
   - new: For each e < μ there are small levels of length > e that disagree with U and with each other (`disagree_below`; that their length can be taken below μ is not in Lean, but each disagreement with U on a common set already occurs at some length below μ, `low` in `audit-bound/scratch/Bnd.lean`)
3. `ROADMAP.md`
   - old: the least ordinal that is not the image of κ under a function in L[U].
   - new: the least ordinal above κ onto which no function in L[U] maps κ.
4. `ROADMAP.md`
   - old: two measures normal up to their own κ⁺ have the same levels (`agree_own_plus`)
   - new: two measures, each normal on κ at a length at least its own κ⁺ of L[·], have the same levels and agree on them (`agree_own_plus`; no measure on all subsets is assumed)
5. `ROADMAP.md`
   - old: [Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/agree-bound/NOTE.md`]
   - new: [Lean; second reader: `lanes/main/agents-2026-12-23/audit-bound/NOTE.md`; `lanes/main/agents-2026-12-23/agree-bound/NOTE.md`]
6. `ROADMAP.md`
   - old: [Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`]
   - new: [Lean; second reader: `lanes/main/agents-2026-12-23/audit-bound/NOTE.md`; `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`]
7. `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`
   - old: Open: κ⁺ many if μ < κ⁺; then the set on which two levels disagree must depend on both of them.
   - new: Open: κ⁺ many if μ < κ⁺; then the i-th level cannot disagree with all later ones on one set y_i in L[U]; sets y_i outside L[U], and sets that depend on both levels, are not excluded.
8. `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`
   - old: This is the only place where i < μ is used.
   - new: This is the only place where i < μ is needed; elsewhere i < κ⁺ is enough.
