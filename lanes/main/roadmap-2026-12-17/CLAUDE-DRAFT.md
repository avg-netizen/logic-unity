# Claude's independent draft (2026-12-17, before reading Astra's report)

Grades: [Lean] checked here · [read] source read this session · [hand] my argument · [conj] conjecture.

## What the sources ask for
- [read] Carlson 2001, §13: "We intend to generalize R_n to structures with embeddings which move ordinals", after
  expecting the core of R_n to reach second-order arithmetic.
- [read] Carlson 2009, abstract and introduction: patterns of order 2 "determine a computable well ordering
  under appropriate assumptions"; the notations must not depend on the hierarchy.
- [read] Carlson 2006 draft: ranked β-calculi are the proof theory meant to go with the patterns.
- [read] Carlson 2001 §13 and Wilken 2021 p. 6: cores relative to constants behave like dilators (Montalbán's Question 27).
So the programme's own next step is: a canonical structure on the ordinals with a moving relation, then the four
theorems Carlson has for R₂ (recognition, unique isominimal copies, computable order, categoricity).

## Central observation
[hand] We already have that structure and have been using it for something else. The canonical ternary relation T is
defined exactly as Carlson defines ≤₁: recursion on the top, finite positive reflection, but with b sent to a. Call
M₁ = (Ord; <, T). It is the order-one moving analogue of R₁. G35(a) asked whether ZFC gives long T-chains. Carlson's own
theorems assume long ≤₂-chains, so assuming long T-chains is in the spirit of the programme.

## Proposed core targets
1. Recognition for M₁. [conj] Given long T-chains, a finite ordered set with a ternary relation occurs in M₁ iff
   (i) T(a,b,c) ⟹ a<b<c, (ii) T(a,b,c), b<d<c ⟹ T(a,b,d), (iii) T(a,b,c), T(b,c,d) ⟹ T(a,c,d). Necessity is [Lean]: `unfold_T`, `top_down`,
   `fuse_at_roof`. (Corrected before the exchange: I first wrote (iii) with the weaker premise T(a,b,d)→ roof d only.
   Law (iii) as stated implies that one. Further hidden laws would refute the conjecture, so look for them first.)
2. Unique pointwise-least copies in M₁ and a computable order on the core.
3. Categoricity of M₁ over the hierarchies satisfying the same closure axioms.
4. The same for rows with several moved points; then relate Candidate A to it (rank against least top).
5. Relative cores as dilators: first case R₁ over constants below τ, expected value the next ε-number after τ.
6. Iterations: finite patterns of embeddings between iterates of one normal measure, then of two. First non-static regime
   with known fine structure, where comparison can be proved and not assumed.
7. Where Candidate A sits. [hand] If r(p_BO) = ψ(Ω_ω), patterns extending p_BO have larger rank, so Candidate A is
   not just a presentation of Core(R₂), against steering §0. Decide how far it goes: first rank above the R₂ core.
8. F against the diagonal of f. Each f(P,·) is dominated by F [Lean]. Is F bounded by a fixed function of max over |P| ≤ n of
   f(P,n)? Yes would give Laver's theorem from a hypothesis below the first ω-Erdős cardinal.

## Prune or park
- Wilken import: RETARGET, not prune (revised after the user's question, still before reading Astra's report).
  * Needed: the order type of Core(R₂), i.e. `coreBound` = 1^∞ (2018 paper; 2021 Theorem 4.2 below υ₁). Components 3, 6, 8, and the
    match with p_BO. In Lean `coreBound` is a supremum with no number attached, so this is open here although published.
  * No consumer found: the part of 2021 that is new there, Theorem 4.2 for all ordinals beyond υ₁.
  * "Published" is not a reason to skip it: the import showed that Theorem 3.36(2) and related lemmas fail as printed (A-R1203), and the
    proof of Theorem 4.2 builds on that section. So its main theorem should not be cited as settled without the repair.
  * Finish line to adopt: coreBound = 1^∞ in Lean. Drop steps needed only beyond υ₁.
- Pure R₂/R₃ beyond the core (`RnBeyondCore*`, ShiftWall steps): no component needs the next ω-power.
- Formalizing further Carlson/Wilken papers without a consumer.
- Total F ⟹ rank existence (CapLT, SameCapBlock): the need was rank existence, now supplied.
- gain n one n at a time; keep only a law for the step n ↦ n+1.
- Native wave classification beyond C (exact strips), G39 spacer padding, evq caps, V/W/B families.
- LU-A-Q12, Q13, Q14 (least sizes of patterns of given rank).
