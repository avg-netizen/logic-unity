# audit-combined-6: second reader for results on one named map and on points

24 December 2026, Claude (Opus 5.6). Read: the definitions and statements named in the task, and the sentences about them in ROADMAP.md, ROADMAP-DETAILS.md and the stage 3 page. Own tests: `scratch/AudRpc.lean`, `scratch/AudOwn.lean` (Lean, scratch only). [hand] is argued here only.

**Result.** No definition is wrong and no theorem says less than its note claims. Four things in the texts say more than is proved. The one that matters now: **`Own` does not say "the maps do more than label points"**, so the question to the user should not be put that way.

## 1. Errors, first

1. **`Own` and the question to the user.** `Own` says: some copy is not already guaranteed by a finite pattern without maps, in that world. It does not say that the maps do more than label points: the map of `blk` is a colour and `blk` meets `Own` in every world (`blk_own`).
2. **`Own` depends on what is listed as "without maps", and the proposed rule for the list does not settle it.** The rule in `content-test`, section 4, puts "relations defined from maps" into the part without maps. But "this partial map belongs to a mover" is itself such a relation. Read literally, the rule makes the part without maps equal to the level, and then no level meets `Own` (`own_self`), `closedMovers` included. The table compares unlike things: `mmp` is measured over `mrp`, `closedMovers` over order alone. Over order alone `mmp` meets `Own` too (`mmp_own_ord`).
3. **"The type of a closed tuple decides what the embeddings can do with it" (ROADMAP.md, `mul_det`) is too strong**, and so is "everything for ω·ξ" in the short answer of `rep-complete`. Proved is `Meet`: the tuple and any tuple of its type have a common image. They need not have the same images. For ω·ξ the closed pairs (0, ω^ω) and (0, ω^(ω+1)) have one type; the first can go to (0, ω^ω), the second cannot, since embeddings never lower a point (`type_not_images`).
4. **Smaller.** `any_ceiling` asks for a *primitive recursive* comparison, and for a list, not for a program that lists. `clF_no_least` holds for every choice of facts between two extremes; the pages leave this out. `abs_iff` needs a nonempty set (the stage 3 page says so, ROADMAP.md does not).

## 2. Does `Own` wrongly rule out a level with moving maps?

- **Of the levels in the project: none that I see.** Only `mmp` is ruled out, and rightly over `mrp`: `mmp_forced` gives the forcing pattern for all worlds at once.
- **In principle, yes, in three ways.**
  - *By listing*: point 1.2. Add to any level its facts about maps as relations, and it fails.
  - *By small or rigid worlds*: where the patterns without maps have only one copy, everything is forced, whatever the maps do (`own_rigid`); so in every finite world over order (`own_finite`). The clause "in every world above some size" is needed for this reason, and it is no help for a level whose worlds are all of that kind.
  - *World by world*: `Forced` lets the forcing pattern depend on the world. A level can fail `Own` in every world although a map between worlds that keeps all copies without maps does not keep the copies with maps (`forced_not_all`; a toy example with constants, not a level that passes). Then "the result is credited to the calculus without maps" would be wrong. The theorem that justifies this sentence, `carries_of_forced`, uses `ForcedAll`.
- **Repair for the third way**: ask that some copy is not forced *from world to world* (`ForcedAll` in place of `Forced`). It is weaker than `Own` (`Own.all`), so every level that met `Own` meets it, and `mmp` still fails (`mmp_not_ownAll`).
- **Suggested wording of the question**: "Should a level count as one with moving maps only if some copy is not already guaranteed by a finite pattern without maps, the same pattern for all worlds? The relations that count as 'without maps' are named with the level. This is a filter: a level whose map is only a colour can pass it."

## 3. Not checked

- Proofs line by line. I read proofs of `abs_iff`, `takes_iff`, `its_selfE`, `param_iff`, `wf_long`, `News.own`; for the rest statements and definitions.
- Statements marked [hand] in the notes, among them: least hulls for `ClM`, stops do not depend on the world above, names of `blk` of type ω², `Own` for β + ξ, `Types` and `Omit` fail for `mrb` and `enx`.
- The programs behind `mrb_passes`, `enx_passes`, `blk_passes` (only that the theorem states `Passes`), and the search by computer in `closure-fixed`.
- `gen_parts`, `mul_news`, `add_news` and the other statements the pages mark as not audited and the task did not name.
- Literature; whether `Own` is known elsewhere.

## 4. What was read and is right

**`rep-complete`.** `Absolute`: the three facts with the quantifier over points restricted to A; the movers in "x can go to z" stay those of the whole world, as the note says (1.3). `TypeEqS`: order, zero, `Easier` (for i ≤ j, k ≤ l), `Tight`, S x = y, "is a value"; "value" quantifies over all ordinals, which is the same as over points, since S z ≥ z. `Meet`, `DeterminedS`: as in the note, every world, every tuple of the type. `abs_iff`, `cut_largest`, `add_undet` (all worlds above ω^(e+2) + ω^(e+1)), `mul_det` say what is claimed, with 1.3 above. `its_selfE` has the hypothesis `StepMap S f`; it is used only for the direction from "S is the identity", and ω·ξ and β + ξ satisfy it.

**`mul-movers`.** `GoE` (that is `ByMov` for ω·ξ), `GoL` and `ClM` are the maps, the weaker class and the closure of section 0 as committed in `54651e3`; section 0 is unchanged in the note. `StopBy` is the first z with x ≤ z ≤ y to which x cannot go. `hull_iff`: every world, every finite set. `no_calculus`: no property of sets that the embeddings of `rep S` keep holds for exactly the finite closed sets, for both classes. The pages say no more. The statement is about these embeddings; the note says so (1.3).

**`named-iterates`.** `takes_iff` holds for every system `Its`; "takes" compares images in one longer iterate. `two_same`: any two levels, δ and δ' limits, V and V' normal, S strictly increasing, every α; no well-foundedness is needed. The pages agree.

**`content-test`.** `News.own` needs least copies without the maps; stated. `blk`: the pattern facts are "σ takes this point to that one"; besides the colour they say that a point is the next one. So "only a colour" is right for σ. `blk_passes`, `blk_types`, `blk_few`, `blk_own`, `blk_news` hold for all its worlds.

**`closure-fixed`, `exponent-next`.** `ClF` is "points fixed whenever y is"; `clF_no_least` in each α ≥ ω³. `mrb`: copies are the finite sets closed in both ways (`mrb_rep`), one mark more than `mrp`. `enx`: `Fst`, `ClN`, `EmbN` are as in section 1 of its note; the mark says "exponent 0 or a successor", no mark "limit"; all α > 0; names exactly below ω^(ω²) (`enx_names`); `ceilingN` is about properties that depend on values only and are kept and reflected by `EmbN`. The pages agree.

**Last additions.** `wf_long`: δ a limit ≥ κ⁺ of L[V], V normal at δ, all well-orders. `kappa_form_plus'`: without "κ infinite". `any_ceiling`, `above_eps`: 1.4. `param_iff`: A ⊆ κ in L_δ[V], every index. `param_differ`: V and V' on the same κ with the same δ. The pages agree.

So the marks † and "not audited" can go for the statements named in the task: `abs_iff`, `cut_largest`, `mul_det`, `add_undet`, `its_selfE`, `hull_iff`, `no_calculus`, `takes_iff`, `two_same`, `blk_*`, `mmp_not_own`, `News.own`, `clF_no_least`, `mrb_passes`, `mrb_rep`, `enx_passes`, `enx_rep`, `enx_names`, `ceilingN`, `wf_long`, `kappa_form_plus'`, `any_ceiling`, `above_eps`, `param_iff`, `param_differ`.

## 5. Checks

- Axioms of 29 main theorems: at most `propext`, `Classical.choice`, `Quot.sound` (`scratch/Ax.log`). Both test files exit 0, same axioms.
- Kernel replay: the lanes' logs cover all modules read. Each module has one commit and no later change, and each compiled file is no newer than its log. Replayed again here because their logs are an hour older than the commit: `Ctt{Def,Tab,Trick,Zero}`, exit 0 (`scratch/kernel.log`).
- No library module added or changed. No safeguard stop. No statement on strength or novelty.

## 6. Corrections

Each old text occurs exactly once (`scratch/corr.py`).

**`ROADMAP.md`**

Old:
> a reason was found afterwards: a set is closed iff *zero*,

New:
> a reason was found afterwards: a nonempty set is closed iff *zero*,

**`ROADMAP.md`**

Old:
> For ω·ξ the type of a closed tuple decides what the embeddings can do with it (`mul_det`); for β + ξ, every β > 0, it does not (`add_undet`).

New:
> For ω·ξ a closed tuple and any tuple of its type have a common image under embeddings into one world (`mul_det`); for β + ξ, every β > 0, two closed tuples of one type need not have one (`add_undet`). This does not say that tuples of one type have the same images: for ω·ξ the pair (0, ω^(ω+1)) has the type of (0, ω^ω) and cannot go to it.

**`ROADMAP.md`**

Old:
> some copy is not forced by a finite pattern without maps (`Own`). `mmp` fails it, the levels of movers and `named-mover` (rule not the identity, along α > ω^ω) meet it, and a trivial level can meet it too (N:content-test, section 4);

New:
> some copy is not forced by a finite pattern without maps (`Own`). It does not say that the maps do more than label points, since a trivial level meets it (`blk`, below), and the answer depends on which relations are counted as "without maps": `mmp` fails it over `mrp` and meets it over order alone, the levels of movers meet it over order alone, `named-mover` (rule not the identity, along α > ω^ω) over `mrp` with first point 0. So this list has to be fixed with each level (N:content-test, section 4; N:audit-combined-6);

**`ROADMAP.md`**

Old:
> for every infinite ρ whose points a program can list without repetition and compare (`any_ceiling`)

New:
> for every infinite ρ whose points have a list without repetition on which a primitive recursive program compares them (`any_ceiling`)

**`ROADMAP-DETAILS.md`**

Old:
> iff each piece, seen from its first point, meets every tuple of its type.

New:
> iff each piece, seen from its first point, is determined: it meets every tuple of its type, that is, embeddings into one world take the two to one tuple. (Tuples of one type need not have the same images.)

**`ROADMAP-DETAILS.md`**

Old:
> The conditions do not measure content: the made-up level `blk`,

New:
> Both depend on the chosen part without maps: over order alone `mmp` meets both along every α > ω (`mmp_own_ord`, `mmp_news_ord`), and if every fact about maps is also listed as a relation, no level meets `Own`. `Own` looks at one world at a time: a level can fail it in every world although its maps restrict the embeddings between worlds (N:audit-combined-6). The conditions do not measure content: the made-up level `blk`,

**`ROADMAP-DETAILS.md`**

Old:
> with two incomparable copies and none below both (`clF_no_least`).

New:
> with two incomparable copies and none below both (`clF_no_least`), whatever facts a pattern records between "one mover takes this pair to that pair" with `Fixed`, and all of order, `Easier` and `Fixed`.

**`ROADMAP-DETAILS.md`**

Old:
> if a program can list the ordinals below ρ without repetition and compare them, there is

New:
> if the ordinals below ρ have a list without repetition on which a primitive recursive program compares them, there is

