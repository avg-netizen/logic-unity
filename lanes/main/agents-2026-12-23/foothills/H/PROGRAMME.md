# Region H: the border of tameness (lane F, 26 December 2026)

Structures on well-orders in a small language; the *picture set* of a structure is the set of finite patterns that occur in it, exact relations included. Three questions for a language: are there countably many picture sets, are they well-quasi-ordered by inclusion, can one decide what occurs. General languages only; ONE MEASURE, RECOVER and rows 21, 22, 29 are not touched.

## The table

| Language over the order | Picture sets | Grade |
|---|---|---|
| finitely many colours | countable, wqo (Higman) | literature |
| neighbours (successor relation) | a chain of type ω+1 | hand |
| one strictly increasing map | countable, wqo; full list | hand, computed (F 2.1) |
| any two of the last three together (colours, neighbours, map) | continuum, antichain | hand |
| one weakly increasing map | continuum, antichain | hand, computed |
| one equivalence relation (classes not convex) | continuum, antichain | hand, computed |
| two increasing maps with a law | list of laws in F sections 2, 4, 5, 6 | hand |
| finitely many maps with finitely many laws | what occurs can be undecidable | hand, on a group from the literature |
| marks that look the same from all smaller points, over one-place maps | as tame as without them | hand |
| commutative sum, strictly increasing | exactly one | literature |
| the same with one named point | continuum, antichain | hand |
| sum strictly increasing on both sides, not commutative | continuum, already with two generators | hand |
| ordinals with their sum, initial segments ω^ξ | a chain of type ω+1, decidable | hand; order Lean |
| sets of ordinals closed under the sum | the border runs inside: note, sections 1–3 | Lean, hand |
| sets closed under the sum and x ↦ ω^x | tame with a member below the first fixed point, else possibly wild: note, section 10 | Lean, hand |
| sets closed under the sum and finitely many Veblen functions, with 0 and 1 | tame exactly for the lists φ_0, …, φ_{n-1} without a gap: note, sections 14–15 | Lean, hand |
| sets closed under the sum, with a unit and one mark | continuum, antichain; first possible below ω³ | Lean, hand |
| sets closed under the sum, φ_0, …, φ_{n-1} and parts, with any marks that no operation reaches | countable, wqo, decidable: note, section 19 | Lean, hand |
| the same without parts, one mark | continuum, antichain | Lean |
| sets closed under the sum and (a, x) ↦ φ_a(x) | two chains, no condition: note, sections 20–21 | Lean, hand |
| ω^ξ with marks that look the same from below | countable, wqo | hand |
| sets closed under the sum, with a unit and infinitely many marks | continuum, antichain | Lean |

## Landmarks

- Büchi: the weak monadic theory of every ordinal is decidable, hence the first-order theory of (ω^ξ, +) (as quoted in arXiv 1803.01418, Bès and Choffrut; that paper shows undecidable fragments for ordinal multiplication).
- Gurevich and Kokorin 1963: all nontrivial ordered abelian groups have the same universal theory.
- Bludov and Glass (arXiv 1008.0507): a finitely presented orderable group with insoluble word problem.
- Higman 1952; Neumann 1949, section 3 (well-ordered sets of positive elements in ordered groups; seen in quotation only).
- Braunfeld and Laskowski (arXiv 2104.12989): for homogeneous structures, tame ages against monadic NIP. Not used.

## Outposts, ranked

1. **Submonoids of the ordinals**: how many picture sets? Source: the whole of ω^ξ is tame, two maps are wild. Test: ω², then ω³. *Climbed.*
2. **Marks that look the same from below**: does a mark ever destroy tameness? *Answered: no for one-place maps and for ω^ξ with sums; yes for sets closed under sums, even with a unit (section 11). One mark is enough for the bad case (section 16).*
3. **Pictures with one alternation (outpost 8 of F)**. *Dead:* wild for one map on ω, since neighbours are expressible.
4. **One law, two maps**: is it decidable what occurs? Test: laws whose group is known not to be orderable. Middle; far from the blocked rows.
5. **Two mixed degrees**: which submonoids without a unit are still tame (section 3, last lines)? Short.
6. **Closure under other operations** (x ↦ ω^x, fixed points) without closure under parts: does the unit theorem have a counterpart? *Climbed (sections 10, 14, 15).*
7. **Finite pictures themselves** (not the sets) are not wqo already for one map (overlapping chains with triangles at the ends). Does a bound on the overlap repair it? Weak.
8. After the fourth climb the region is essentially done; what is left is ranked in section 23 of the note.
