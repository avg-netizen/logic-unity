# audit-named: second reading of `named-mover`

Date 2026-12-24. Read: `../named-mover/NOTE.md`, the modules `RoadCrossRootMainBenchNmv{Sys,Lift,Inf,Red,Level,Rule,Iff,Ext}.lean`, the table row in ROADMAP.md, the paragraph "One named map" in ROADMAP-DETAILS.md. No module is changed. Grades: [Lean] library, [scratch] own Lean file `scratch/Aud1.lean`, not in the library, [computation] search in a finite box, [hand].

**Result.** No error found in a definition or a main theorem. `nmv_passes_iff` is about `Level.Passes` as it stands, for all worlds and all patterns; nothing is weakened. What needs correcting is wording: the condition "copies start at 0" is presented as a gap of the method, but the main theorem is false without it.

## 1. Wrong or misleading

1. **The condition on 0 is needed, not a convenience.** NOTE, Weak 4, gives as reason "my systems do not describe it". For S x = 1 + x without the condition the pattern "two equal steps, the middle point fixed by S" has no least copy: 0, ω, ω·2 and ω, ω+1, ω+2 are copies, and a copy below both would be 0, ω, x with x ≤ ω+2, but the steps must be equal (`free_not_least`, every world α > ω·2). So the level of 1 + ξ passes with the condition and fails without it (`zero_needed`) [scratch]. The table row in ROADMAP.md does not mention the condition.
2. **With the condition, the shift is no embedding of its own level.** The embeddings must keep 0. For a map S that takes steps to steps, S as a map from α to γ is an embedding of `fam S` iff S 0 = 0 (`self_emb`, `mv_step`) [scratch]. So ω·ξ is one, and β + ξ with β ≠ 0 is not: the level names the shift, but the shift does not carry its copies to copies.
3. **"Order with one named map" says too little.** The patterns are those of `mrp` (order, comparison of distances, tight pairs, closed under stops) with a constant 0 and the graph of S.
4. **`Types` does not fail because of 0.** "`Types` and `Omit` fail already for that reason" (NOTE, Weak 4) is true, but `Types` would fail anyway, as for `mrp`: the pair 0, 2 is not closed under stops (`types_zero`, every S) [scratch]. For `Omit` I expect the same [hand].
5. **Which sets are copies does not depend on S** (`fam_exact`). S restricts only which pattern a set can be a copy of. `clS_copy` is a special case of `fam_exact` and does not use closure under preimages. The content about `ClS` is `exists_hullS`.

## 2. Not checked

- The proofs in `NmvSys` (`bound_const`, `exists_theta`, `bound_free`): statements read; the proofs were checked by Lean and the kernel only. The other modules I read, the bookkeeping for `Primrec` only briefly.
- The program was not run. β ≥ ω^ω not treated. No literature.
- The modules of `named-rep`, which were being written.

## 3. The questions

**1. Definitions.** `fam S`: one S : Ordinal → Ordinal for all worlds. The world α has the points below α. A pair (i, j) in a pattern asks S (x i) = x j. If S x ≥ α, no pair with x as source holds in α; nothing else is said about x, also not by the embeddings (`Emb` asks S x = y → S (g x) = g y only for y < α). Patterns cannot say S x ≠ y. Contradictory lists of pairs are patterns that occur nowhere. `mv b h x` = ω^(b 0) + ω^(b 1) + … + the sum with exponents replaced by `bar h`; `lift` is defined by a chosen sum, and `lift_sm` shows that every sum gives the same. `bar` is the identity from ω on; this is a choice, and it is what makes ω·ξ a case (`mv_mul`, on all ordinals). The five parts are `Level.Passes`, written out in `Aud1.lean` as an `example`.

**2. `nmv_passes_iff`.** Hypothesis: h strictly increasing; b any list. From right to left: one program compares names in all worlds (`nmv_uniform`); the program for occurrence depends on the world (as `Passes` allows). `Computable h` enters through the table of values of h and through the bound for the search. The programs are not uniform in h: the proof distinguishes whether h k − k is bounded. From left to right only comparison in the world ω^ω is used: the least copy of 0, 1, ω, …, ω^n, S(ω^n) ends in ω^(h n) for large n, and this is compared with plain chains. Right. In a sense h is put in by hand and read out again; the content is that nothing else is needed.

**3. The others.**
- `nmv_least`: every strictly increasing h, every world. Right; the solutions of a system are closed under minimum. The same proof works for every strictly increasing map of all exponents in place of `bar h` (`least_H`) [scratch].
- `fam_agree_iff`: every S, also not increasing. Right. One direction needs only that a world agrees with itself; the other that worlds are initial segments with the same S. So agreement here is no more than least copies.
- `fam_recover`: right, every S. The embeddings are defined by the author and mention S and 0.
- `info_iff`: right. It says: for some pattern, in some world. It compares with the structure of the pattern itself; `nmv_news` in `content-test` is stronger.
- `exists_hullS`: right, for the maps `mv b h` only.
- `spike_not_least`: right; `spike` is strictly increasing. It does not take steps to steps (`spike_not_step`) [scratch], so it is far from the maps of the level. For all S with S (x + ω^ε) = S x + ω^(f ε), f strictly increasing, and S 0 < ω^ω least copies exist and all worlds agree (`step_least`) [scratch]. This answers part of Weak 1. For S 0 ≥ ω^ω I expect the same [hand].

**4. The condition on 0.** Natural as a constant: 0 is the least index, and every finite set lies in a copy that contains it (`fam_full`). Needed: see 1.1. What fails without it is `nmv_least`, and with it agreement, comparison and the five parts. `fam_agree_iff` does not use it in an essential way [hand]. In a box (up to 3 steps, exponents below 7 and two infinite ones, first point with up to 3 terms, up to 3 pairs) failures appear for 1 + x, ω + x, and 1 + (h with h 0 = 0, h 1 = 1, h n = n+1); none for ω·x, 1 + ω·x or other tested h with β = 0; the smallest have 2 steps, and none has 1 step [computation, `scratch/nozero.py`, `nozero3.log`]. With the condition no failure in the box, as proved.

**5. How trivial is the level?** A point is a finite list of exponents. The level compares such lists, and S acts on the finite exponents by h. Infinite exponents are fixed by S and all alike. So:
- every name has its value below ω^(ω+ω), in every world, and a pattern that occurs anywhere occurs in every world from ω^(ω+ω) on (`names_low`, every strictly increasing h) [scratch];
- the level knows nothing of an ordinal beyond that, of κ, a measure or iterates. Its knowledge is: finite systems h(a) = b, a = n, n ≤ h(a), a < b in ℕ, and a finite number of infinite exponents.
It is more than `mrp`: there names stay below ω^ω (`mrp_named`), here ω^ω itself gets a name if h is not the identity (`nmv_news`).
The two roadmap texts claim nothing false. They leave out the condition on 0 (table), that it is needed, and how little lies behind the level.

## 4. For the lane `named-rep`

- Nothing you use is wrong. The condition on 0 has to stay.
- Your embeddings also keep "is no value of S". Then S itself is an embedding for no S ≠ identity, once the world has a point that is no value: that point goes to a value [hand].
- Full types of sets closed under stops, 0 and preimages (ranks of the steps, graph of S, which points are values): in a box (up to 4 steps, exponents below 9 and three infinite ones) every type has a least copy, for 13 maps β + h [computation, `scratch/fulltype.py`, `fulltype.log`]. So richer patterns should be possible.

## 5. Checks

`scratch/Aud1.lean`: EXIT 0, axioms of the main statements at most propext, Classical.choice, Quot.sound. The eight modules: 201 declarations, no other axioms (`scratch/AxNmv.log`); no `sorry`, no `native_decide`; kernel replay of all eight, exit 0 (`scratch/kernel.log`). No safeguard stop.

## 6. Corrections

Each old text occurs exactly once in its file (`scratch/corr.py`).

1. **ROADMAP.md**
   Old: | Order with one named map S of the indices (`nmv`): S acts on
   New: | `mrp` with first point 0 and one named map S of the indices (`nmv`): S acts on
2. **ROADMAP.md**
   Old: `nmv_passes_iff` [Lean, statements read by the main thread, not audited] |
   New: `nmv_passes_iff` [Lean, second reader N:audit-named]. Without the condition that copies start at 0 the level of 1 + ξ has a pattern with three points and no least copy, so it fails |
3. **ROADMAP.md**
   Old: Here the map adds conditions on the copies unless it is the identity (`info_iff`) |
   New: Here the map adds conditions on the copies unless it is the identity (`info_iff`). All names have values below ω^(ω+ω), and all worlds from there on have the same patterns |
4. **ROADMAP-DETAILS.md**
   Old: The pattern may say S x = y for one increasing map S of the indices, the same for all worlds; copies must start at 0.
   New: The patterns are those of `mrp`; they may also say S x = y for one map S of the indices, the same for all worlds, and copies must start at 0. This condition is needed: without it the level of 1 + ξ has no least copy for "two equal steps, the middle point fixed" (copies 0, ω, ω·2 and ω, ω+1, ω+2). With it, S = β + … is an embedding of its own level only for β = 0.
5. **ROADMAP-DETAILS.md**
   Old: this can fail (`spike_not_least`).
   New: this can fail (`spike_not_least`), but not for a map with S 0 < ω^ω that takes each step by a power of ω to such a step, with one increasing map of the exponents.
6. **ROADMAP-DETAILS.md**
   Old: The named map adds conditions on the copies unless it is the identity (`info_iff`). The copies are the finite sets that contain 0 and are closed under stops, and the empty set (`fam_exact`).
   New: The named map adds conditions on the copies of some pattern unless it is the identity (`info_iff`). Which sets are copies does not depend on S: the finite sets that contain 0 and are closed under stops, and the empty set (`fam_exact`). What the level knows of the ordinals is small: a point is a finite list of exponents, S acts on the finite ones by h, and the infinite ones are all alike. All names have values below ω^(ω+ω), and all worlds from there on have the same patterns.
7. **ROADMAP-DETAILS.md**
   Old: Open: β ≥ ω^ω, a condition for arbitrary maps, families that do not fit together, what restriction preserves, iteration, strength [Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`].
   New: Open: β ≥ ω^ω, a condition for arbitrary maps, families that do not fit together, what restriction preserves, iteration, strength [Lean, second reader, whose own additions (need for the condition on 0, maps that keep steps, bound ω^(ω+ω)) are Lean in scratch only: `lanes/main/agents-2026-12-23/audit-named/NOTE.md`; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`].

For the author of `named-mover/NOTE.md`, Weak 4. Old: without it the value at the first point is a free sum of powers and my systems do not describe it.
New: without it the theorem is false: for 1 + ξ the pattern "two equal steps, the middle point fixed" has no least copy (`../audit-named/NOTE.md`).
