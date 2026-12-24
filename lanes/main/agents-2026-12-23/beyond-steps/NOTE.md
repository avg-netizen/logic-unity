# beyond-steps: which relations between points do not factor through sizes of steps

24 December 2026, Claude lane (Opus 5.6). Modules `RoadCrossRootMainBenchBys{Test,Refl,Its,Map}` (namespace `MainBenchBys`). [Lean] is checked in Lean, no second reader yet; [hand] is argued here only; [memory] is literature from memory, not looked up.

**Result.** Relations that do not break up into sizes of steps exist, but among those looked at none is a new source of a calculus. They are of three kinds: the next power (y = ω^x), parameters that are too large (β + x = y for β ≥ ε₀), and reflection (≤₁, ≤₂), which is stage 0. For one measure, relations on the points alone never depend on the measure, in the two exact senses of section 3. **Recommendation: no level on the points alone.**

## 0. Weak or missing

- **"Never sees the measure" is proved in two forms only**: for what is defined from points, order and maps applied to points (`points_only`), and for bounded formulas in one iterate with parameters from L_δ[V] (`same_truth`, `def_dep`). Not covered: elements of the iterates that are not points, comparison of κ_x with x as ordinals, unbounded formulas over L_δ[V], several measures.
- `points_only` is close to a tautology. Its content is `redIso`: the points of any system with their order and maps are the indices with theirs. "Defined from" enters as "invariant under isomorphism of systems".
- `rf_core` speaks of the core (the points in least copies) and gives "at most ε₀". Whether the core of reflection by all increasing maps has height exactly ε₀, and whether this relation is ≤₁ on all ordinals, is open. Whether it breaks up into sizes is not decided either; I expect not.
- `rf_core` covers one reflection relation. For a pair of relations of the kind ≤₁, ≤₂, both given by maps, the library has the theorem to use (`categoricity_orderTwo`), but its hypotheses were not checked for maps.
- "Breaks up into sizes" means: seen by some stage `tower n`. Being outside this ladder says little. y = ω^x is outside, and it only asks for the next notation.
- The eight relations of `clos` are treated by hand, except sums, constants and indecomposable points.
- Mixed: no answer, see section 2. No literature search.

## 1. The test

Let R be a relation on m-tuples of ordinals, and C a calculus with ceiling γ (`Cal γ`).

**C sees R** (`Dep C R`): if c and c' are copies of the same pattern, then R holds at given places of c iff it holds at the same places of c'. This is the same as: the embeddings of γ keep and reflect R (`dep_iff`) [Lean].

**R breaks up into sizes of steps** (`Steps R`): some stage `tower n` sees R. Then all later stages see it (`dep_mono`) [Lean]. Such relations are closed under and, not, and renaming or identifying variables [Lean]; not under quantifiers.

**What follows** (`Steps.below`) [Lean]: there is n such that each finite tuple has the same order and the same R-facts as a tuple below `tow n`. So R holds somewhere below ε₀ if anywhere (`Steps.first`).

**The test in the negative direction** (`not_steps`) [Lean]: a relation that holds somewhere, but never with all points below ε₀, does not break up. One may first combine R with relations that do break up, and identify variables.

**A ceiling of another kind.** For each R there is a least γ such that every finite tuple has the same order and R-facts as a tuple below γ: there are countably many finite types, and each needs one witness [hand]. So in this weak form a ceiling always exists, and the question is only where it lies. If R breaks up, it lies below ε₀. The converse is false [hand]: let R(x) say "x < ω₁ is a successor, or x ≥ ω₁ is a limit". All finite types occur below ω², but at each stage some map takes a successor below ω₁ to a successor above it. The strong form, one embedding of γ for each tuple as in `Cal.from_below`, was not examined for general R.

## 2. The relations of the library

| relation on indices | breaks up? | reason, ceiling | grade |
|---|---|---|---|
| order | yes, stage 0 | ω | Lean `Steps.lt` |
| x = c, c < ε₀ | yes | maps of stage n+2 fix all ordinals below `tow n` (`tower_fix`) | Lean `steps_const` |
| x + y = z | yes, stage 1 | step maps are additive (`step_add`) | Lean `steps_add` |
| x is a power of ω | yes, stage 1 | | Lean `steps_indec` |
| `clos`: 1, marks ω^(ω^j), consecutive marks | yes, stage 4 | all marks lie below ω^(ω^ω) and are fixed | hand |
| `clos`: x·ω^(ω^j) = y | yes, stage 4 | on leading exponents it is ε ↦ ε + ω^j | hand |
| `clos`: seeds ω^(ω^ω·ξ) | yes, stage 4 | all exponents of the exponent are ≥ ω, and ω is fixed | hand |
| named map ω^c·x = y, c < ε₀, so also ω·ξ | yes | on exponents it is ε ↦ c + ε | Lean `steps_mul` |
| named map β + x = y | **iff β < ε₀** | for larger β only the parameter β = β + 0 is too large | Lean `steps_shift` |
| y = ω^x | **no** | x = ω^x holds first at ε₀ | Lean `not_steps_pow` |
| ≤₁, order alone | **no** | no x < ε₀ reaches a power of ω above it, ε₀ reaches everything | Lean `one_not_steps` |
| ≤₁ and ≤₂ of order two | **no** | the first pair x <₂ y has x = ε₀·ω | Lean `row_one_not_steps`, `two_not_steps` |
| Mixed | cannot be asked yet | | |

- `mul_rigid` (below ω^ω at most one copy) fits: from stage 3 on the maps fix all ordinals below ω^ω.
- For `clos` this only says that the relations are kept by step maps. It says nothing about deciding occurrence along ω or listing minimal copies (row 21, not touched).
- **Ceilings of ≤₁ and ≤₂** [Lean, library]: a hierarchy with ≤₁ alone has core height at most ε₀ (`SoundHierarchy1.coreHeight_le_eps0`), and for Carlson's relation the bound is ε₀ (`coreBoundN_one_eq_eps0`). For ≤₁ and ≤₂ it is C = `coreBound` > ε₀ (`coreBoundN_strictMono`, `coreBoundN_two_eq_coreBound`), where C is also Buchholz's and Wilken's ordinal in the library's formulation (`height_is_buchholz`, `height_is_wilken`).
- **So ≤₁ alone names the same ordinals as the tower, those below ε₀, and still is seen by no single stage.** Only ≤₂ goes further.
- [memory] These relations and the value ε₀ for ≤₁ are Carlson's (2001, for patterns with addition; 2009 and 2011 for order two); the calculation of the core for order two is Wilken's. In Lean the library cites "Carlson 2001, Theorem 9.1" for the categoricity theorem used below.
- **Mixed**, by its definition only: worlds are over ℕ, copies are admitted charts, and the embeddings are a parameter. The test asks what the embeddings keep, so it has no meaning before these and the least copies are settled. That is row 11; stopped there.

## 3. Relations from the maps between iterates, one measure

**General statement 1** (`redIso`, `points_only`) [Lean]. Take a system of iterates M_α with points κ_x and maps M_α → M_γ given by increasing maps of the indices. The points, with their order and the maps applied to them, are isomorphic to the indices with theirs. So every relation defined from these alone, with quantifiers of any order over points and maps, is the same for all levels L_δ[V] and all normal measures.

**General statement 2** (`same_truth`, `def_dep`) [Lean]. Let φ be a bounded formula with parameters from L_δ[V]. If two tuples of points have the same order, φ holds for both or for neither, also in two different iterates. So the relation φ defines on the points is seen by order alone, stage 0. The measure decides which formulas are true, never which points satisfy them. Example [hand]: for A ⊆ κ in L_δ[V], "κ_x is in the image of A" holds for all x if A ∈ V, and for none otherwise. (Known as indiscernibility of the critical points [memory: Gaifman, Kunen].)

**Does this kill all relations on the points?** It kills the hope to see the measure. It does not make all of them break up into sizes: statement 1 leaves every relation on the indices, for example ≤₁. The three candidates:

- **A. "Some map fixes κ_x and all points below, takes the points between κ_x and κ_y below κ_y, and moves one of them."** Breaks up: it says x + ω ≤ y (`moves_iff`, `moves_steps`) [Lean], because maps only move indices up, so a finite distance leaves no room. Without "moves one of them" the identity does it, and the relation is trivial.
- **B. Reflection by maps.** x ⊑ y if each finite set F of points below κ_y is the image, under a map between iterates, of points below κ_x, where the points of F below κ_x stay fixed and ⊑ itself is kept and reflected on F. In Lean this is `Rf T` for a class T of increasing maps of the ordinals that contains the identity and is closed under composition; `rf_iff` is the definition by recursion. **For every such T this is a hierarchy with one sound reflection relation (`rfHier`), so its core is an initial segment of (ε₀, <, ≤₁) (`rf_core`)** [Lean, with `categoricity_orderOne` of the library]. So no choice of maps gives new patterns: it is stage 0 with one relation, or less. Without "⊑ is kept" it only says, for x < y, that x is a limit [hand].
- **C. The point as an ordinal: κ_x = x** (well-founded iterates, V a measure on κ). Neither general statement covers this, and it does depend on κ, δ and V. It does not break up, since its first solution lies above κ [hand, with the test]. But it is one closed unbounded set of indices below θ (`two_club` gives a club of solutions), used like a parameter: the same kind of fact as x = ω^x. I see no finite calculus in it.

## 4. Recommendation

**None on the points alone.**
- To see the measure, a calculus needs elements of the iterates that are not points, for example values f(κ_x) of functions f in L_δ[V]. That is row 22. I stopped there.
- To get beyond ε₀ without the measure, reflection is the only source found here, and by `rf_core` the version with maps and one relation gives nothing new. With two relations one would expect stage 0 again, by `categoricity_orderTwo` [conj for maps].
- y = ω^x as a relation would lead to the next known notations (ε-numbers, then the Veblen functions) [hand]. That would be the line of `exponent-lift` once more.

Suggested next target, short: the same two general statements for iterates of **two** measures, where the points have two colours. If they hold, a relation on coloured points depends only on the indices and colours, and one knows in advance what a named map there can give. Besides this: a second reader for `Cal`, `lift`, `tower_*` and the modules here.

## 5. Checks

Official build exit 0 (4425 jobs). All 24 main statements use only propext, Classical.choice, Quot.sound (`scratch/Ax.lean`). Kernel replay exit 0 for the four modules. Rows 11, 20, 21, 22, ranks of tapes and statements on consistency strength were not touched. No safeguard stop.

## 6. Suggested text for the two roadmap files

**ROADMAP.md**, old: "Calculi of another form are not covered."
new: "Relations that no stage of this line sees: y = ω^x, and the reflection relations ≤₁ and ≤₂ of stage 0 (`not_steps_pow`, `one_not_steps`, `two_not_steps`). For one measure, a calculus on the points κ_x alone cannot see the measure: what is defined from points, order and maps applied to points is a statement about the indices (`points_only`), and a bounded formula with parameters from L_δ[V] cannot tell apart two tuples of points of the same order (`same_truth`). One reflection relation defined by the maps between iterates has as core an initial segment of (ε₀, ≤₁) (`rf_core`) [Lean, not audited, N:beyond-steps]. So no level on the points alone is planned. Calculi with other elements of the iterates are not covered."

**ROADMAP-DETAILS.md**, old: "Not covered: calculi from movers that are not of this form, named maps."
new: "**Which relations are outside this line.** A relation R on ordinals breaks up into sizes of steps if some stage sees it, that is, the embeddings of `tower n` keep and reflect it (`Dep`, `dep_iff`, `Steps`); then each finite tuple has the same order and R-facts as one below `tow n` (`Steps.below`). This holds for x + y = z, x = c and ω^c·x = y with c < ε₀, and for β + x = y iff β < ε₀ (`steps_add`, `steps_const`, `steps_mul`, `steps_shift`), so for the named maps ω·ξ and, with β < ε₀, β + ξ. It fails for y = ω^x, for ≤₁ and for ≤₂ (`not_steps_pow`, `one_not_steps`, `row_one_not_steps`, `two_not_steps`). For iterates of one measure: the points with their order and maps are the indices with theirs (`redIso`, `points_only`); two tuples of points of the same order satisfy the same bounded formulas with parameters from L_δ[V] (`same_truth`, `def_dep`); reflection of one relation by maps between iterates, for any class of increasing maps with the identity and closed under composition, has as core an initial segment of (ε₀, <, ≤₁) (`rf_core`, from `categoricity_orderOne`). Open: the exact height of that core, two relations given by maps, several measures. Not covered: elements of the iterates that are not points [Lean, not audited; `lanes/main/agents-2026-12-23/beyond-steps/NOTE.md`]. Also not covered: calculi from movers that are not of the form of `lift`."
