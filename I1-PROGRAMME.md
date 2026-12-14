# What "the general I-1 programme" means here

Written 2026-12-14 at the user's request, so that every agent reads the
phrase the same way. **Read this before working on anything labelled I-1.**

## The meaning

When the user says **"general I-1"**, **"the full I-1"** or **"the general
I-1 programme"**, they mean the **original** problem I-1 as Carlson states
it, not any single statement in this repository.

Carlson, *Patterns of resemblance of order 2* (APAL 2009), introduction
(text in `projects/inverse/logic-lineages/timothy-j-carlson/text/2009-patterns-of-resemblance-of-order-2.txt`):

> This paper continues the investigation into the patterns formed by
> embeddings between initial segments of structures on the ordinals. The
> goals are twofold: to eventually find an ultrafinestructure for large
> cardinal axioms based on embeddings and to derive computable well
> orderings which can be used for proof theoretic analysis.

Register entry (`projects/inverse/logic-lineages/OPEN-PROBLEMS.md`, I-1):
extend patterns of resemblance (finite isomorphism types of
Σₙ-elementarity on the ordinals) to patterns coding *embeddings*, so as to
obtain notation systems that mirror the large-cardinal hierarchy and
complement inner model theory. The lineage register records the residual
as: a recursive finite-pattern calculus, recognition and the core,
iteration and comparison, and a notation system spanning the intended
large-cardinal hierarchy. Related source texts: Carlson, *Categoricity for
patterns of order 2* (2011); *Ranked β-calculi I* (draft 2006); Wilken
2018, 2021 introductions.

## What it does NOT mean

The Lean predicate `general_i1` (`∀ P, Valid P → Ranked P`: every valid
basic Laver pattern of Qi has a rank) and notes that say "general I-1" in
that sense are about **one narrow component**: the well-foundedness of one
candidate calculus. Proving it would not settle I-1. In new notes and
commit messages call it **"rank existence"** (or "the rank-existence
statement"), and reserve "general I-1" for the programme.

## The components, and where they stand

State as of `d037840` (2026-12-14). Grades: Lean = kernel-checked here;
paper = argument in a note, not formalized; open = no substantive result.
Update this table when a component moves, with the commit and the note.

| # | Component (Carlson's sense) | State | Grade |
|---|---|---|---|
| 1 | **A structure of embedding patterns that move ordinals** | Qi's basic Laver patterns are one concrete candidate (finite configurations of rank-into-rank embeddings). Reflection systems (`CrossRepo/ReflectionCertificates*.lean`, `ReflectionCompletion.lean`: `Sys`, `ImageSys`) describe patterns as finite reflections of configurations. A nonempty full system exists in ZFC from ordinal diagrams (`notes/I1-G32-ELEMENTARY-DIAGRAM-FULL-SYS.md`). | Lean, one calculation on paper |
| 2 | **Reconstruction of embeddings from patterns** | Arity 3 is the least arity at which finite-arity powerset maps determine the embedding; arity 2 fails at a measurable; full agreement in L[U] (logic-lineages, `notes/opus-wind-down-review-2026-11-18.md`). | hand proof, root-reviewed |
| 3 | **Recursive calculus and core: which finite patterns occur** | Validity of Qi's patterns is a decidable syntax. Realized: every valid pattern under I3 (Qi); a pattern of length L under a virtually (L+1)-huge* cardinal (`notes/I1-G31-MASTER-PROOF.md`); in ZFC the clean two-leaf tree (`ReflectionCleanTwoLeafZFC.exists_zfc_clean_twoLeaf_cert`) and some wide-row families. No recursive description of the realized patterns, analogous to Carlson's core for R₁ and R₂, at any embedding level. | partial |
| 4 | **Well-foundedness of the induced ordering** (rank existence, the narrow `general_i1`) | Proved without large cardinals for p_BO, native starters (and an unbounded native family with genuine high M insertions), Covered, short patterns and other families. Open in ZFC in general; follows on paper from virtual large cardinals (G31, referee note G37: pass with fixes, no outside review). Failure reduced to one deterministic bad spine (`notes/I1-FIRST-BAD-PERMANENT-FRAMES.md`). Certificates ⟹ ranks in Lean (A-R988, A-R990). | Lean in part, paper in part |
| 5 | **Comparison: a computable order on patterns, notations for its order types** | Not built. Ranks give an order but no algorithm compares two patterns; advance completion can raise or lower a rank (`notes/I1-NORMALIZATION-RANK-DISTORTION.md`). | open |
| 6 | **Calibration: which ordinals and which large cardinals** | Ordinals: L(1) ≤ rank-exact witness, L(1) < gain 2 (A-R983); exact gain 2 open; Qi's r(p_BO) = ψ(Ω_ω) unchecked; rank of p_init unknown. Cardinals: one-way bound, pattern length L ↦ virtual hugeness height L+1 (G31); no lower bound, no level-by-level match. | Lean (ordinals), paper (cardinals) |
| 7 | **Categoricity: patterns occur in the same order across reasonable hierarchies** (Carlson 2011 for order 2) | Not addressed for embedding patterns. Evidence against a canonical form: no largest reflection system; no pure-order definable predicate certifies the two-leaf tree (`notes/I1-G32-PURE-ORDER-OBSTRUCTION.md`). | open, with obstructions |
| 8 | **Iteration** (register residual) | Only the finite critical orbits used in G31. | open |
| 9 | **Proof-theoretic use** (β-calculus, ordinal analyses with these notations) | Untouched. | open |
| 10 | **Complement to inner model theory** | Arity-3 reconstruction in L[U]; G31's hypotheses are consistent with V = L; no systematic link to fine structure. | fragment |
| 11 | **Laver tables** (if the programme is to cover Laver–Steel phenomena) | Totality of Qi's f does not give totality of Laver's F (`notes/I1-G36-LAVER-F-INTERFACE.md`). | open |

## What is left, in the user's order of the programme

1. **A recursive core for one embedding level:** characterize, in ZFC,
   exactly which finite patterns are realized at the first level that
   moves ordinals. Nearest targets: the canonical suitable five-entry fact
   (the "overlap"), which hull and club methods cannot produce; the
   all-row certificate of the two-leaf tree, then all forests.
2. **Comparison and notations:** a computable comparison of patterns and
   notations for their order types (for Qi's patterns, computing ranks:
   gain 2, p_BO).
3. **Categoricity:** prove that the order of embedding patterns does not
   depend on the ambient hierarchy, or show that it fails.
4. **Large-cardinal correspondence:** turn G31's one-way bound into a
   correspondence (does realizing patterns of length L need some virtual
   or rank-into-rank strength? is there a level-by-level match?).
5. **Proof theory:** a β-calculus analysis using these notations.
6. **Laver tables:** the link from patterns to Laver's F.

Rank existence (component 4) is the well-ordering step of component 5.
Closing it alone does not close I-1.
