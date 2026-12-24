# audit-movers: second reading of mover-rep and closed-delta

23 December 2026, Claude lane (Opus 5.6). No module is changed. [Lean] means checked in Lean; for this note that is `scratch/Clo.lean` and `scratch/Cld.lean`, single files against the official build, not library modules. [hand] is argued here only.

**Result.** I found no false theorem in either lane. In A the words are too wide in three places, and the naturalness of the closure is a choice. In B one sentence of ROADMAP.md leaves out a hypothesis.

## 1. Wrong or too wide

1. **ROADMAP, line 25, two levels are mixed up.** The paragraph on `mrp` was put in front of "Along ω this says nothing about moving maps … The embeddings are the maps that follow the shifts (`Follows`)". These sentences are about `closedMovers`; now they read as if they were about `mrp`. Corrections 3 and 4.
2. **"From the maps between iterates alone"** is too wide. `shift_iff` treats only maps M_α → M_γ that come from an increasing map of the indices, and only their values at the points κ_i. The closure is defined on the bare order α. Other elementary maps between iterates, and other points, do not occur. Correction 1.
3. **"Embeddings described without patterns"** is true word for word, but the description (`Scales`) uses the powers ω^ε, so it is the arithmetic form of the two relations. The class is narrow: from ω to ω the embeddings are only the translations n ↦ a + n (`scales_om`). The map n ↦ 2n is an increasing map of indices, it keeps and reflects which finite partial maps belong to a mover (`dbl_keeps`), and it is no embedding (`dbl_not_scales`). So `emb_moves` holds for the embeddings but does not characterize them, and recovery does not give back all maps the level starts from [Lean].
4. **ROADMAP, row ONE MEASURE: `agree` has a hypothesis that is not named.** The maps into the two iterates along θ must have the same values at all ordinals below δ and δ'. The lane does not prove it in any case, and its note says so. `agree_club` has no such hypothesis. Correction 5.
5. **closed-delta: "No condition that κ = κ'"** is true, but nothing is gained: the hypothesis of `agree` gives κ = κ' [hand]. If κ < κ', then the second map fixes κ (`pi_fix`) and the first one moves it, since κ ≤ κ_i < j(κ). Correction 6.

## 2. Not checked

- The copied modules of closed-delta (`Los, Iter, Theta, Step, Stage, Seed, Maps, Tail, Diag`): statements read, proofs not. In the other modules of both lanes I read the definitions and statements, and the proofs only in part; there I rely on Lean.
- The definitions below them (`NormalAt`, `IterOf`, `IsIter`, `Lev`) were checked by earlier audits; I read `NormalAt`, `IterOf`, `IsIter`, `levS`, `levZ`, `clubZ` again.
- Whether the closure or the calculus is known from the literature. Whether a well-founded iterate can fail to be a level when ω·δ ≠ δ.
- The lane mover-maps (`mmp`), which landed while I was reading; I read only the first half of its note. The text on low-delta that came into row ONE MEASURE meanwhile.

## 3. A: mover-rep

**A1. The closure.** Its definition has no ordinal arithmetic: `Mover`, `Stop`, `Cl` speak of increasing maps and least points only; x + ω^ε comes in by theorems (`tight_iff`, `stop_iff`). It does not depend on details:
- maps α → α in place of maps into longer orders give the same stops (`stop_self`) [Lean];
- "add the least z ≥ x over which y is tight", the closure from the other side, has the same finite closed sets [hand: both say that neighbours are tight].

**But there are other closures of the same kind**, with other results:

| closure | what it gives |
|---|---|
| `Cl`: x < y, add the first point to which x cannot go while y stays | finite hulls, steps ω^ε, the calculus `mrp` |
| `ClF`: add each point that every mover fixing y also fixes | z with y = z + n (`fixed_iff`); finite hulls (`clF_hull`) [Lean]. It is the usual "all points determined by y". Other closed sets: 0, ω·2 is closed here and not under `Cl` (`clF_new`). No calculus is known; not examined |
| `ClI`: x goes to x', add the first point to which y can go | x' + (y − x); for α closed under addition no finite closed set has two points (`clI_small`) [Lean]. No finite calculus |

So `Cl` is natural and not made up from the calculus, but it is one of several choices. The reason for it is that it leads to powers of ω. For `ClF` the same questions could be asked.

**A2. The statements.**
- `mrp_rep`: as in the note. In the second part S is assumed finite and closed; for S' this follows. That part is close to the definition, because `Iso` uses the two relations that the patterns contain. The content is in the first and the last part: every finite closed set has a pattern, and every structure with the laws occurs in each α ≥ ω^ω.
- `mrp_passes`: all five parts, for all ordinals. The program for occurrence depends on α, as the definition `Occ` allows; for α < ω^ω it contains α.
- `min_parts`: for each diagram there **exists** one finite list for all worlds. The sentence in ROADMAP.md can be read as one list for all diagrams. Correction 2.
- `Tight` is not needed as a separate relation: in a structure with the laws the comparison of the steps determines both relations (`laws_unique`).
- Small worlds, by reading the statements: along α = 0 only the pattern without points occurs; along finite α one kind for each size up to α; for ω < α < ω^ω occurrence is decided from α. No statement is empty or false there.
- **A description of the embeddings without powers of ω exists** (`scales_char`) [Lean]: g is an embedding iff it keeps and reflects which finite partial maps belong to a mover, and takes finite closed sets to closed sets. This I would call "described without patterns", and it makes the embeddings depend on nothing but movers and closure. The second condition cannot be left out (n ↦ 2n).

**A3. Is the calculus trivial?** It is small and exactly known: a pattern with n + 1 points is a weak order of n steps, all weak orders occur (`weak_orders`), different ones have different copies [hand, from `copy_iff`]. This is Cantor's normal form with the exponents compared. Along ω there is one kind for each size, and the copies are the intervals. As a calculus there is nothing beyond weak orders. What the theorems add is the link to the maps: the weak order decides which partial maps extend (`moves_pattern`), and the minimal copies of any diagram of points and maps come from finitely many closed patterns (`min_parts`).

| condition from test-content | `mrp` | the trail (test-content) |
|---|---|---|
| finitely many kinds for each size (`Few`) | yes | yes |
| each finite set lies in a copy (`Lies`) | yes | yes |
| each finite set is a copy (`Types`) | no | no |
| leaving out points gives a pattern (`Omit`) | no | no |

So by these conditions alone `mrp` cannot be told from the trail, one of the known tricks. It is not one of them in substance: its relations are defined from the maps, the same in all worlds, and no numbering or constant is built in. That is a reason given by a reader, not a condition that is tested. Along ω the level is no more than the order with intervals as closed sets; that would also meet the second way word for word [hand]. So the second way does not measure content either.

**A4. Decision 7, second way, clause by clause.**

| clause | state for `mrp` |
|---|---|
| closure defined from the intended structure | met for the index order with its increasing maps (`Cl`, `shift_iff`); the iterates enter only through the points κ_i |
| closure justified on its own | **judgement.** For: no arithmetic in it, robust (`stop_self`), finite hulls. Against: `ClF` is as natural and gives other closed sets |
| fixed beforehand | **cannot be seen**: closure and patterns are in one commit; the note says so itself |
| the calculus represents all finite closed diagrams, with the intended copies | met (`mrp_rep`) |
| a theorem on what restriction to finite observations preserves | met: `moves_pattern`, `min_parts` (existence). Not kept: the closed set around a given copy (`hull_large`) |
| embeddings justified on their own | met with `scales_char`; **judgement** whether so narrow a class is wanted (along ω only translations) |
| more than lying in a larger copy | met: a representation of the closed sets is proved, not only `Lies` |
| comparison under iteration | not treated in mover-rep; mover-maps says that the patterns see only the order of the indices (`iter_copy`; not checked here) |
| strength bounds from both sides | open |
| use in a proof | open |

**For the user to decide:** (1) is `Cl` the right closure, or should `ClF` be examined too; (2) are embeddings accepted that exclude maps such as n ↦ 2n; (3) do patterns count that decide the maps but do not contain them. For (3) see `mover-maps/NOTE.md`: the level `mmp`, whose patterns contain the maps, has the same copies, so (3) is a question of words. If all three are accepted, the second way itself is met; strength bounds and use in a proof are missing, and the comparison under iteration has no content from the measure. So `mrp` does not pass the full completion test.

## 4. B: closed-delta

The theorems named in ROADMAP.md say what is written there, except for `agree` (section 1, point 4). `scratch/Cld.lean` states `ultrapower_level` and `compare_theta` again with all hypotheses written out.
- **ω·δ = δ** (`Omc`, with δ > 0) says that ω^ω divides δ [Lean, `Cld.lean`]. Every closed δ = ω^(ω^a), a > 0, has it; κ + ω^ω has it and is not closed for κ ≥ ω^ω [Lean].
- **Hypotheses.** `level_closed`, `ultrapower_level`: V normal on κ < δ for the sets and functions in L_δ[V], functions from L_δ[V], length a well-order, the iterate well-founded. `theta_closed`, `ultrapower_theta`, `compare_theta`: also θ regular, uncountable, above |δ| (and above the size of the second length). `compare_theta` allows different κ and different lengths. `stage_add`, `stage_compare`: a stage is given, which exists if the iterate is well-founded. `agree_club`: all stages below θ of both structures are well-founded.
- **They are not empty**: from a normal measure on all subsets there are examples for each δ > κ with ω·δ = δ, with well-founded iterates along all well-orders (`exists_at`, `exists_closed`, `exists_near`).
- **New parts.** `Ord`: `Lx` compares finite sets by the last difference; `lx_min` is right as stated, for classes of finite sets below one d. `Name`: `od_all` needs that e is a limit above d and that the set of the levels below d is in L_e[V]; both are supplied in `exists_src`. `Omega`: `omega_lt` proves ω < κ from normality at δ, also for countable κ. `Choice`: the choice is right almost everywhere, not everywhere, and only this is used for Łoś. `Unif`, `Img`: each b < δ is treated, not only closed ones. `Mul`: `iterate_closed` needs δ closed; from ω·δ = δ alone only ω·δ' = δ' follows. `Agree`: `same_of_maps` needs one predicate for both images.

## 5. Checks

`scratch/Clo.lean`, `scratch/Cld.lean`: exit 0, no `sorry`; axioms at most propext, Classical.choice, Quot.sound, also for 17 theorems of closed-delta. Kernel replay of the ten modules `Ord` … `Main` of closed-delta that are not copies and of the five modules of mover-rep: exit 0 for all 15, one module at a time (`scratch/kernel-each.log`; a first run with all together was stopped at the memory limit of 16 GB). The nine copied modules were not replayed.

## 6. Corrections

ROADMAP.md, each old text occurs once.

1. Old: "**From the maps between iterates alone one gets a closure:** for x < y add the first point to which x cannot move while y stays."
   New: "**From the increasing maps of the indices, which are the maps between iterates seen on the points κ_i, one gets a closure:** for x < y add the first point to which x cannot move while y stays. It is one of several natural choices; the points that are fixed with y give another one, with finite closed sets and no calculus so far (`audit-movers/scratch/Clo.lean`)."
2. Old: "embeddings described without patterns (`scales_iff`), and one finite set of closed patterns for the minimal copies of any finite diagram of points and maps, movers going into longer orders (`min_parts`; no program yet)."
   New: "embeddings described without patterns (`scales_iff`): the maps that keep and reflect which finite partial maps extend and take finite closed sets to closed sets (`scales_char`, same file; from ω to ω only n ↦ a + n), and for each finite diagram of points and maps one finite set of closed patterns for its minimal copies, movers going into longer orders (`min_parts`, existence; a program for maps that must belong to movers is `min_program`, below)."
3. Old: "**Along ω this says nothing about moving maps:** there a pattern is in the class iff"
   New: "**Along ω the level `closedMovers` says nothing about moving maps:** there a pattern is in its class iff"
4. Old: "The worlds have order only and no measure. The embeddings are the maps that follow the shifts (`Follows`)"
   New: "The worlds of both levels have order only and no measure. The embeddings of `closedMovers` are the maps that follow the shifts (`Follows`)"
5. Old: "and the agreement of stages (`agree`, `agree_club`), so ample δ are not needed there; well-founded iterates are a hypothesis throughout [Lean, not audited; `lanes/main/agents-2026-12-23/closed-delta/NOTE.md`]."
   New: "and the agreement of stages on a club (`agree_club`); if the maps into the two iterates along θ have the same values at all ordinals below δ and δ', which is a hypothesis, the levels and measures agree (`agree`). So ample δ are not needed there; well-founded iterates are a hypothesis throughout [Lean, second reader: `lanes/main/agents-2026-12-23/audit-movers/NOTE.md`; `lanes/main/agents-2026-12-23/closed-delta/NOTE.md`]."
   Also old: "and along ω they say nothing. [Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/mover-rep/NOTE.md`]."
   New: "and along ω there is one kind of pattern for each size (`along_om`) [Lean, second reader: `lanes/main/agents-2026-12-23/audit-movers/NOTE.md`; `lanes/main/agents-2026-12-23/mover-rep/NOTE.md`]."

`closed-delta/NOTE.md`:

6. Old: "No condition that κ = κ'."
   New: "κ = κ' is no hypothesis, but it follows from the one on the maps [hand]."

`mover-rep/NOTE.md`:

7. Old: "These are the maps between iterates: finitely or infinitely many pairs"
   New: "These are the maps between iterates that follow an increasing map of the indices, seen on the points κ_i: finitely or infinitely many pairs"
