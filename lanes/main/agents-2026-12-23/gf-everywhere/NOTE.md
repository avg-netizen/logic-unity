# The smaller case of Kruskal's theorem in all consequences and in the paper

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1637-claude-opus56-gf-everywhere` · components 5 and 8, not a blocked row. No safeguard stopped this work.

`gfSent`: Kruskal's theorem for the terms over one constant c, g (one place) and f (three places).

## Missing, and weak points

1. **Section 10 of the paper is new and has had no reader but its author.** The earlier readings do not cover it. The request says so.
2. **The paper goes a little further than Lean there.** It treats every source, legal or not, so sums may have terms without an atom. Lean has the map for legal sources only. The theorem is the same, because src U is always legal; but for terms without an atom the steps 10.2 (3) and 10.4 are [hand], with a test (section 4).
3. **Covering is not included.** That over each base step a later tape covers an earlier one (`kt_stp0Good_prv`) still needs more: from `gfSent` nothing is known about it.
4. Not shown: that `gfSent` is needed (`wo-kruskal-back`), nor that it is weaker than KT(Σ) over RCA₀. "Smaller" means fewer symbols.
5. No second reader yet for the Lean module. For the root file see section 5.

## 1. Every base step, and the consequences [Lean]

Module `RoadWeakBaseGfSen`. All sentences are derived in RCA₀, except the last.

| Name | Says |
|---|---|
| **`nd_stp0WO_prv`** | no sequence of canonical codes descends **iff** over every base step with a constant number of rows, not 0, the canonical tapes are a well-order |
| **`gf_stp0WO_prv`** | `gfSent` ⟹ the well-order over every such base step (`kt_stp0WO_prv`, by Gemini, has KT(Σ) here) |
| `gf_stpWO_prv` | the same for the steps with a given first row (`stpWOSent`) |
| `gf_phi_prv`, `gf_gam_prv` | `gfSent` ⟹ no descent in the notations below φ(1,0,0,0), below Γ₀ |
| `gf_pa_prv`, `gf_u2_prv` | `gfSent` ⟹ no contradiction in Peano arithmetic, nor in the system with set variables |
| `kt_gf_prv` | KT(Σ) ⟹ `gfSent` |
| **`pi1_gf`** | Π¹₁-CA₀ derives `gfSent` |

So the answer to point 1 is yes, and the map is not needed a second time: the order of the tapes over a step is the order of their sources (`tLt_prt`, `sources`, `carry`, all by Gemini), so everything goes through `ndSent`. For the converse the step ε is enough.

## 2. The paper

**About the same length** (501 lines, before 495; 64 thousand bytes, before 63), so the theorem is now stated with the smaller case.

| Changed in `finite-paper/PROOF.md` | Why |
|---|---|
| Title, theorem (b), claim 2 | the hypothesis is KT(c,g,f), explained in one sentence |
| 1.4 | trees over c, g, f instead of Σ; two facts on embeddings |
| 3.4 is gone | sources need no tree of their own |
| 7.3, 7.4 | only what is still used; the monotone laws, with the longest proof there, are gone |
| 9.3 to 9.5, 9.7 to 9.9 are gone; 9.6 is now 9.3 | only the old section 10 used them |
| Section 10 is new | the trees τ_i(u), σ_i(s), ε(x), ν(k) (in Lean `QQ`, `QS`, `EE`, `NU`); 10.4 has the four statements in one induction |
| 11, 14, the table in 6, 15 (6), 17 (9, 11), 18 (item 4, list of inductions) | adapted |

Part (b) still uses nothing after section 10. To keep this, the map was extended to terms without an atom (point 2 above); with legal sources only, part (b) would need sections 12 and 13. The version with KT(Σ) is in git, commit 190899c, and in `finite-proof-second/PROOF.md`.

`finite-paper/LEAN-NAMES.md`: rows 1.4, 2.4, 7.3, 7.4, 9.3, 10, 11, the theorem and 14.1; a paragraph on where text and Lean differ; the names of the old form are kept in one line.
`paper-package/REQUEST.md`: the hypothesis in the claim and in "not claimed"; a sentence that section 10 and what serves it were written after the last reading. It is still a draft; nothing was sent.
Not changed: `finite-paper/NOTE.md` and its programs; they describe the form with KT(Σ).

## 3. Texts for the pages

Each old text occurs once in its file.

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
- Whether the answer for Mixed needs its hypothesis KT(Σ), a statement about trees.
```
New:

```
- Whether the answer for Mixed needs its hypothesis, a case of Kruskal's theorem for finite trees. The smallest case known to be enough has one constant and symbols with one and three places (section 2).
```

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
if KT(Σ) holds, the canonical tapes, which are the standard forms of the language, are well-ordered.
```
New:

```
if KT(Σ) holds, the canonical tapes, which are the standard forms of the language, are well-ordered. A smaller case is enough: that for one constant and symbols with one and three places.
```

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
| yes, `Uni.kt_cod_prv` | `audit-finite-2`, `audit-final` |
```
New:

```
| yes, `Uni.kt_cod_prv` | `audit-finite-2`, `audit-final` |
| **So does Kruskal's theorem for the terms over one constant c, g (one place) and f (three places), a case that KT(Σ) implies** | `Uni.no_descent_of_gf` | yes, `Uni.gf_cod_prv`, `Uni.kt_gf_prv` | no second reader yet |
```

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
| `Bat.tp_WO` | yes, `Uni.kt_stpWO_prv` | `audit-combined-20` |
```
New:

```
| `Bat.tp_WO` | yes, `Uni.kt_stpWO_prv` | `audit-combined-20` |
| The smaller case (c, g, f) is enough for every base; and the well-order over every base is equivalent to: no sequence of canonical tapes over ε descends | `Uni.tp_WO_of_nd`, `Uni.nd_of_tp_WO` | yes, `Uni.gf_stp0WO_prv`, `Uni.nd_stp0WO_prv` | no second reader yet |
```

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
[`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`].
```
New:

```
[`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`]. So it derives the smaller case too [`pi1_gf` in `RoadWeakBaseGfSen.lean`].
```

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
| yes, `Gts.Hil.nd_u2_prv` | `read-gentzen-sets` |
```
New:

```
| yes, `Gts.Hil.nd_u2_prv` | `read-gentzen-sets` |
| Both follow from Kruskal's theorem for the terms over one constant and symbols with one and three places | | yes, `Uni.gf_pa_prv`, `Uni.gf_u2_prv` in `RoadWeakBaseGfSen.lean` | no second reader yet |
```

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
it is not claimed that KT(Σ) is needed for the well-order of the canonical tapes,
```
New:

```
it is not claimed that KT(Σ) or the smaller case is needed for the well-order of the canonical tapes, that the smaller case is weaker over RCA₀,
```

**lanes/main/weak-base/EXPOSITION.md.** Old:

```
a short text for an outside reader in `lanes/main/agents-2026-12-23/finite-paper/PROOF.md`, not read by an outside reader yet;
```
New:

```
a short text for an outside reader in `lanes/main/agents-2026-12-23/finite-paper/PROOF.md`, with the smaller case (c, g, f) as the hypothesis, not read by an outside reader yet;
```

**lanes/main/mixed/EXPOSITION.md.** Old:

```
no infinite sequence of them descends [`rca_main`].
```
New:

```
no infinite sequence of them descends [`rca_main`]. For the second part a smaller case is enough, that for the terms over one constant and symbols with one and three places [`gf_cod_prv` in `RoadWeakBaseWoKruskalSen.lean`; no second reader yet].
```

**lanes/main/mixed/EXPOSITION.md.** Old:

```
The second one is not needed [`AnyStep.unique_reading`, `Uni.kt_stp0WO_prv`, by Gemini, read by `integrate-gemini-1`].
```
New:

```
The second one is not needed [`AnyStep.unique_reading`, `Uni.kt_stp0WO_prv`, by Gemini, read by `integrate-gemini-1`]. Here too the smaller case is enough; and the well-order over every base is equivalent over RCA₀ to: no sequence of canonical tapes over ε descends [`gf_stp0WO_prv`, `nd_stp0WO_prv` in `RoadWeakBaseGfSen.lean`; no second reader yet].
```

**lanes/main/mixed/EXPOSITION.md.** Old:

```
It gives "KT(Σ) is enough for the well-ordering of τ".
```
New:

```
It gives "KT(Σ), and already the case for one constant and symbols with one and three places, is enough for the well-ordering of τ".
```

**ROADMAP.md.** Old:

```
(`kt_stp0WO_prv`) [Lean, by Gemini, second reader N:integrate-gemini-1].
```
New:

```
(`kt_stp0WO_prv`) [Lean, by Gemini, second reader N:integrate-gemini-1]; `gfSent` is enough for this and for the consequences on arithmetic (`gf_stp0WO_prv`, `gf_pa_prv`, `gf_u2_prv`), and Π¹₁-CA₀ derives it (`pi1_gf`) [Lean, no second reader yet; N:gf-everywhere].
```

**ROADMAP-DETAILS.md.** Old:

```
over RCA₀, KT(Σ) makes the canonical codes a well-order, and they are linearly ordered without it.
```
New:

```
over RCA₀, Kruskal's theorem for the terms over c, g (one place), f (three places) makes the canonical codes a well-order, and they are linearly ordered without it. (Until the afternoon of 24 December the hypothesis was KT(Σ); the reading was of that form. Section 10, which maps expressions to these terms, is new and has had no reader but its author; N:gf-everywhere.)
```

## 4. Test of the paper's section 10 [computation]

`scratch/any_source.py`: 900 expressions and 900 sums with random stages, exponents and terms without an atom, i ≤ j ≤ 1, two seeds. About 897,000 embedded pairs for (A) to (D), none false. Also twice 2,500 sources, 4,779 of these 5,000 not legal: 1,365,359 embedded pairs for 10.5, none false. Controls that fail as they should: absolute stages; "no atom" written like the seed.

## 5. Checks

Official build 5974 jobs, exit 0. Axioms: propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`. leanchecker: exit 0. I changed no existing Lean file. The committed `RoadRootWeakBase.lean` does not import `RoadWeakBaseGfSen`; an uncommitted version of it in the working tree, not mine, already does.
