# short-inside: a short first level that lies in L[V']

24 December 2026, Claude (Opus 5.6), subagent. ONE MEASURE (a), after `short-levels`. No safeguard stop. Grades: [Lean] built and replayed; [hand] argued here only; [source, from memory] standard, not looked up.

## 1. What is missing

- **That κ < κ' alone puts the short level into L[V'] is not proved** (section 4). So the case is not closed; it now has a plain sufficient condition.
- **Two sets are assumed in L[V'], not one:** L_δ[V] and V ∩ L_δ[V]. Together they are the structure (L_δ[V], ∈, V). That the second set alone is enough (build L_δ[V] from it inside L[V']) is [hand] only. I did not look at the first set alone.
- As in `short-levels`: κ' = θ is an uncountable regular cardinal, δ < θ, and the iterate of length θ is assumed to be well-founded.
- The case "V normal at κ⁺ of L[V]" of `close-a`, section 3, is still [hand]. Its step "iterate inside L[V']" is no longer needed. Missing in Lean are now three lemmas:
  1. for δ < κ⁺ of L[V], a subset of κ in L[V] codes (L_δ[V], ∈, V);
  2. this subset is in L[V'] (from `two_kappas`, and because the stages of the iteration keep the subsets of κ, `sub_iff`);
  3. the collapse of a well-founded relation on κ that is in L[V'] is in L[V']. `rec_mem` (section 3) should give this.

## 2. The theorem [Lean]

**`short_inside`.** Let V be a normal measure on κ for L_δ[V], δ a limit, δ < θ, θ regular and uncountable, and N the iterate of length θ, well-founded. There is a limit e ≥ δ, e > θ, such that for every V' that is normal on θ at a length δ' ≥ θ⁺ of L[V']:
if L_δ[V] and V ∩ L_δ[V] are elements of a level of L[V'], then N is isomorphic to L_e[V'], with κ ↦ θ. So the long side stays where it is.

The number e depends on the first level only. No measure on all subsets of θ is used, and V' need not be known on sets outside L[V'].

## 3. How it is proved

The iteration is not repeated inside L[V']. No direct limits, no ultrapowers and no well-foundedness inside L[V'] are needed.

1. **The critical points guide** (`crit_tail`) [Lean]; this was [hand] in `short-levels`. A set of L_e[C] that contains a closed unbounded subset of θ contains all critical points from some index on.
2. **The critical points as ranks.** The library writes an element of the iterate as a name: a function f of L_δ[V] with increasing indices i_0 < ... < i_n. The critical point of index b is the place, among the ordinals of the iterate, of the name (b, identity). On the names take the relation: the indices of the second are among those of the first, and the first element is smaller. The rank of a name is then the place of its element (`rank_iff`).
3. **All this is in L[V']** (`crit_set`), by three recursions along ordinals:
   - the products of V for n variables, all n at once (`tr_iff`, `tr_set`);
   - the tuples with their indices (`tp_set`);
   - the ranks (`rk_set`).
4. **One general lemma for the three** (`rec_mem`): if S(σ, ·) is given by one bounded formula from fixed sets of L_a[V'] and from S below σ, then S below ρ is a set of L_{a+ρ+ω}[V'], for every V'. The method at limits is that of `dg_mem`. This lemma can be used elsewhere.
5. The set E of the critical points is then a guide in L[V'], and `level_of_guide` ends the proof.

**Facts on absoluteness.** The library had bounded formulas over a level (`Uf`, `Bq`, `BF`), the closure of the short level under sections by V (`amen`), and `large_iff_club` with `crit_club`. New is only `rec_mem` with its three uses.

## 4. When does κ < κ' give the hypothesis by itself?

If V is normal at κ⁺ of L[V], it does: (L_δ[V], ∈, V) is coded by a subset of κ in L[V], and `two_kappas` puts this subset into L[V'] [hand; close-a, section 3]. In general I expect it from the fine structure of mice (Dodd and Jensen: a short level is coded by a subset of κ definable over it, and the comparison keeps this definition) [source, from memory, not looked up]; our ultrapowers keep bounded formulas only, so this is not available here.

## 5. What rests on whom

The modules on one measure used here (`RoadCrossRootMainPlain*`, `RoadCrossRootMainCoit*`): earlier Claude sessions. No Gemini result was used, and `gemini-measure-long-orders` was not opened.

**Checks.** `lean/LogicUnity/CrossRepo/RoadOneMeasureInsideRec.lean`, `...InsideTruth.lean`, `...InsideTuple.lean`, `...InsideName.lean`, `RoadOneMeasureInside.lean`: official build 3895 jobs, EXIT 0; kernel replay exit 0 for all five; axioms propext, Classical.choice, Quot.sound; no `sorry`.

## 6. Texts

1. ROADMAP.md, "Open in ONE MEASURE (a)". Old: "and it holds if a guide, such as the club of critical points, is in L[U′] (`short_of_guide`) [Lean, N:short-levels];"
   New: "and it holds if the short level and its part of U are elements of L[U′] (`short_inside`) [Lean, N:short-levels, N:short-inside]; open is whether κ < κ′ alone gives this;"
2. ROADMAP-DETAILS.md. Old: "Open: whether L[V'] always contains such an E."
   New: "The critical points are such a set, and they are in L[V'] if L_δ[V] and V ∩ L_δ[V] are elements of levels of L[V'] (`crit_tail`, `crit_set`); so then the iterate is L_e[V'] (`short_inside`) [Lean, `RoadOneMeasureInside`, `lanes/main/agents-2026-12-23/short-inside/NOTE.md`, no second reader yet]. Open: whether κ < κ' alone puts these two sets into L[V']."
