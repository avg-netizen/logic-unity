# named-iterates: a named map along the iterates of one measure

Date 2026-12-24. Modules `RoadCrossRootMainBenchNit{Base,Sys,Lev,Two}.lean`, namespace `LogicUnity.CrossRepo.MainBenchMrp`. Grades: [Lean] library, not audited; [hand].

**Result.** On the iterates of L_δ[V], S x = y is a statement about a map between iterates, and this map is canonical. For S = β + ξ it is the map into the stage M_β, iterated. But the patterns are the same for all levels L_δ[V]. So comparison under iteration holds for this level, and it holds because the level sees only the indices.

## 1. Weak or missing

1. **Nothing about the measure.** `its_copy` and `its_same` hold for every system of structures with points and maps that act on the points as on the indices (`Its`); normality, δ and well-foundedness are not used. So "two levels have the same patterns" is no comparison theorem about measures, but the statement that the patterns cannot tell them apart.
2. **"Takes" speaks about points only.** The pattern fact is S x = y for indices. The map given by S acts on all of M_α, but what it does with other elements is not in the patterns. That it is determined by its action on the points (`map_unique`) uses that it fixes the images of L_δ[V]; the patterns do not say this either.
3. **The iterate of a stage does not have the same patterns at the indices of L_δ[V]**, in general. Exact condition below (`above_iff`), for maps that take steps to steps. For other S only `above_conj`.
4. **The comparison at θ does not keep copies index by index.** If κ ≠ κ' it moves the first point, and every nonempty copy contains the first point (`two_zero`). At a club of indices the points agree, but there the named map is the identity (`two_club`). So the comparison gives nothing to the level with a named map. How it moves copies away from the club is described only by "same ordinal" (`init_pt`).
5. `two_club` is for the maps `mv b h`, h strictly increasing. For an arbitrary increasing S a common club need not exist: S may have no fixed points at all [hand].
6. Hypotheses. `NitLev`: δ any limit above κ, V normal on κ for L_δ[V]; `shift_stage`, `stage_ord`, `stage_map`, `stage_patterns` need M_β well-founded (that is what `Stg` gives by `exists_stage`), not M_{β+α}. `NitTwo` from `init_pt` on: θ regular and uncountable, all iterates of length < θ well-founded; `two_theta` and `two_club` also |δ|, |δ'| < θ. I used `theta_compare`, from which `limit_compare_theta` is proved, because it speaks about the iterates with their points; there is no version of my theorems in the plain form of `RoadCrossRootMainPlainAle`.
7. Not treated: iterates by several measures, sums as operations, lists of functions on κ.

## 2. Step 0

`NitBase`: `zero_needed`, `free_not_least`, `self_emb`, `mv_step`, `least_H`, `step_least`, `spike_not_step`, `names_low`, `types_zero`, as in `audit-named/scratch/Aud1.lean`.

## 3. The named map is a map between iterates

M_α is the iterate along α, κ_x its points, x < α (`aleIts`).
- `Its.takes_iff`, `Its.takes_at`: S x = y iff the map M_α → M_γ given by S takes κ_x to the image of κ_y under the map given by the inclusion α ≤ γ; for some γ, or for every γ that contains all S x.
- `map_unique`, `over_unique`: a map M_α → M_γ that keeps bounded formulas, fixes the images of the elements of L_δ[V], and takes κ_x to κ_σ(x) for all x, is the map given by σ. So `takes_any`: S x = y iff any map of this kind for S takes κ_x to κ_y.
- `stage_ord`: the iterate of the stage M_β along α is M_{β+α}, with point x going to κ_{β+x}. `stage_map`: the map given by τ goes to the map that is β + j ↦ β + τ j above β and the identity below β.
- `shift_stage`: for S = β + ξ the map M_α → M_{β+α} given by S is the iterated map L_δ[V] → M_β: it takes the image of y to the image of j(y), and the point x of the iterate of L_δ[V] to the point x of the iterate of M_β. So β + x = y iff the x-th point of the iteration that starts with M_β is κ_y.
- `Its.its_maps`: the map M_α → M_γ given by σ keeps all patterns iff σ is an embedding of `fam S`. `Its.its_self`: the map given by S itself keeps them iff S 0 = 0. So ω·ξ does, and the map into a later stage does not, because the first point moves.

## 4. Same patterns

- `Its.its_copy`: define order, `Easier`, `Tight`, "first point" and "S takes this point to that one" by the maps between the iterates. The copies on the points are the copies of `fam S` on the indices.
- `stage_patterns`: the iterate of the stage M_β has the same patterns at its own indices x. At the indices β + x of L_δ[V] these copies start at β, and S is replaced by β + j ↦ β + S j.
- `above_iff`: let S take steps to steps. The copies that start at β, with S itself, are the copies moved by β, iff S β = β + S 0. For β' + ξ: iff β' + β = β + β' (`above_shift`). For ω·ξ: iff ω·β = β (`above_mul`).
- `two_same`: two levels, any κ, κ', δ, δ', any α: the same patterns at the same indices, also at length θ. `two_theta`, `init_pt`, `two_zero`, `two_club`: what the comparison at θ does with the points (section 1.4).

## 5. In plain words

**What the level says and `mrp` does not.** `mrp` says of a finite set of points which distances can be moved to which. The level with a named map also says of two points that one particular map between iterates takes the first to the second: for β + ξ the map into the stage β, for ω·ξ the map that sends the x-th point to the (ω·x)-th. If the map is not the identity on the exponents this gives names to points that `mrp` cannot name, κ_{ω^ω} for example (`nmv_news`, lane `content-test`).

**What it still does not see.** The measure V, the sets in it, κ and δ: all levels L_δ[V] have the same patterns. The other elements of the iterates. The difference between the start and a later stage, except through S and the first point. Indices from ω^(ω+ω) on: no names there, and all worlds from there on have the same patterns (`names_low`). In all this it is like `mmp`; the extra knowledge is arithmetic of the indices.

## 6. Checks

Official build of the four modules: completed, exit 0 (last lines: `scratch/build-end.log`). 117 declarations, axioms at most propext, Classical.choice, Quot.sound (`scratch/AxNit.lean`, `AxNit.log`). Kernel replay of the four modules: exit 0 (`scratch/kernel.log`). No `sorry`, no `native_decide`. No existing module changed. No safeguard stop.

## 7. Suggested text

Old texts occur exactly once in their files (`scratch/corr.py`). Short text for ROADMAP.md: 1 and 2. Full text for ROADMAP-DETAILS.md: 3.

1. **ROADMAP.md**
   Old: All names have values below ω^(ω+ω), and all worlds from there on have the same patterns | N:named-mover |
   New: All names have values below ω^(ω+ω), and all worlds from there on have the same patterns. On the iterates of one L_δ[V] the fact S x = y says that the map between iterates given by S takes κ_x to κ_y (`takes_iff`, `takes_any`), but all levels L_δ[V] have the same patterns (`two_same`): nothing is said about V or κ [Lean, not audited, N:named-iterates] | N:named-mover |
2. **ROADMAP.md**
   Old: for moving maps, comparison under iteration and strength;
   New: for moving maps, strength (comparison under iteration is settled for `mmp` and `nmv`: the patterns see only the indices, N:named-iterates);
3. **ROADMAP-DETAILS.md**
   Old: what restriction preserves, iteration, strength [Lean, second reader, whose own additions (need for the condition on 0, maps that keep steps, bound ω^(ω+ω)) are Lean in scratch only: `lanes/main/agents-2026-12-23/audit-named/NOTE.md`; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`].
   New: what restriction preserves, strength [Lean, second reader: `lanes/main/agents-2026-12-23/audit-named/NOTE.md`; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`; the second reader's additions are in the module `RoadCrossRootMainBenchNitBase` (`zero_needed`, `self_emb`, `step_least`, `names_low`), not audited]. **Along iterates** [Lean, not audited; `lanes/main/agents-2026-12-23/named-iterates/NOTE.md`]: let M_α be the iterate of L_δ[V] along α, δ any limit, with the points κ_x, x < α. There is exactly one map M_α → M_γ that keeps bounded formulas, fixes the images of L_δ[V] and takes κ_x to κ_S(x) (`map_unique`), and S x = y iff it takes κ_x to κ_y (`takes_any`). For S = β + ξ and a well-founded stage M_β this is the map L_δ[V] → M_β, iterated α times (`shift_stage`). Copies defined by such maps are the copies on the indices (`its_copy`), so two levels have the same patterns along every α (`two_same`), and so has the iterate of a stage at its own indices. At the indices of L_δ[V] these copies start at β, and S becomes β + j ↦ β + S j (`stage_patterns`); for S that takes steps to steps this is S itself iff S β = β + S 0 (`above_iff`), for ω·ξ iff ω·β = β. In the comparison of two levels at θ, an isomorphism to an initial part takes κ_x to κ'_y iff they are the same ordinal (`init_pt`); at index 0 only if κ = κ' (`two_zero`); on a club both are x, and there every `mv b h` is the identity (`two_club`). So the level says which map between iterates is meant, and nothing about V, sets in V, κ or δ.
