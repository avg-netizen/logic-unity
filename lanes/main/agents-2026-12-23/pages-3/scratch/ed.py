import sys
M='lanes/main/mixed/EXPOSITION.md'; T='lanes/main/track-a/EXPOSITION.md'
E={M:[
("*For rule 5* take S `(2,3,4,5)`.",
"""*For rule 2* take the tape `(0,1,2)(0,1,2,3)(0,3,4)`: here a = 0, so the last row is dropped, and the rank is 0. In S `(1,3,4,5)` the row to be copied is `(0,1,2,3,4)`; its entry 2 is not smaller than 1, not at least a = 3, and does not occur in `(1,3,4,5)`. So the last row is dropped here too, and the rank is that of S, 1. *For rule 5* take S `(2,3,4,5)`."""),
("(Places are counted from 0, without the argument of the function.)",
"""(Places are counted from 0, without the argument of the function.)

*How the word gives a* [`amount_atom`, `amount_copy`]. The letters 0, …, d−1 stand for k₁, …, k_d. The letter d + i points back to the letter number i of the word, counted from 0; it must stand before the letter that points. The empty word gives 0. If the last letter stands for k, it adds the rank of k on the right. If the last letter points back to the letter number i, let t be the part of the word from there up to the last letter, without it. Replace the last letter and t by 2, 4, 8, … copies of t, where letters that point into t move with their copy; the value is the supremum of the values of these words. Examples with d = 1, where x is the rank of k₁: the words 0, 00, 01, 010, 011, 012 give x, x·2, x·ω, x·ω + x, x·ω², x·ω^ω *(checked in Lean, `Amt.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`)*."""),
("So the rank is the first value above C of the Veblen function over ε that has the coefficient C at place C [`move_eq`].",
"""So the rank is the first value above C of the Veblen function over ε that has the coefficient C at place C [`move_eq`].

*With a word that is not empty.* The term *move s s (s) 0* has 45 rows: the 24 rows above, and then a block of 21 rows for the letter 0,

    (3,4,25,26)(0,1,2,25,26,27)/3(3,4,25,27,28)(0,1,2,25,28,29)/3(3,4,25,27,29,30)/3(0,1,2,25,30,31)/3
    (0,1,2,29,31,32)/3(29,31,32,33)(29,31,32,33,34)(32,33,34,35)(0,1,2,33,35,36)/3
    (0,1,2,27,36,37)/3(27,36,37,38)(27,36,37,38,39)(37,38,39,40)(0,1,2,38,40,41)/3
    (0,1,2,25,41,42)/3(25,41,42,43)(25,41,42,43,44)(42,43,44,45)(0,1,2,43,45,46)/3

Now a = C, so the rank is the value number C of the same function. With the word 01 there is one row more, `(0,1,2,25,46,47)/3`. Its entry 25 is the number of the first row of the block to which the letter 1 points back; now a = C·ω *(both tapes computed, `Word.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`)*. So a letter that stands for a term costs a block of rows, and a letter that points back costs one row."""),
("The definition is finite. That actual embeddings stand behind it",
"""*The test.* Row by row: put the numbers of the list for the entries of the row, which gives y₀ < … < y_m, and let l be the step. The row passes if there is a word w in j whose critical point has the number y₀ and which sends the point number yᵢ to the point number yᵢ₊ₗ for all i with i + l ≤ m. It is enough to look at 2ᴺ words, one for each element of the Laver table with 2ᴺ elements, where N is larger than all yᵢ, and to compute in this table [`solve_iff`, `witness_iff`]. Example: for the stem and the list 0, 1, 2, 4, 256, the first two rows ask for a word that sends 0 to 1, 1 to 2 and 2 to 4; j itself does. The third row asks for a word with critical point 0 that sends 0 to 2, 1 to 4 and 2 to 256. The definition is finite. That actual embeddings stand behind it"""),
("and for the names added later `PageN.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`.",
"for the names added later `PageN.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`, and for the last ones `PageP.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`."),
],T:[
("*Example.* The mark 1 of `tables` is",
"""For example, (0; {1}) and mark 1, which is (1; {0, 1}), are the same name: adding the place 0 to the first gives (u₀(0); {0, 1}), and u₀(0) = 1.

*The arrow of a word on a critical name.* On marks the arrow of the word c is known: it sends mark n to mark c(n), where c(n) is the point to which c sends n. For any other name x, first make omissions until x has become a mark, say mark m; this is always possible (law 5). Let c′ be the word that comes from c by the same omissions, where the omission of i turns a word c into uᵢ·c. The arrow of c sends x to the one name that these omissions turn into mark c′(m). There is exactly one such name, and it does not depend on the omissions chosen [`Respects.exists_unique`, `Respects.value`]. So here law 4 is made into the definition.

*Example.* The mark 1 of `tables` is"""),
("We mean Carlson's pure patterns of order 2, with the relations ≤₁ and ≤₂. Every such pattern has a least copy in the ordinals [`patterns_occur`].",
"""We mean Carlson's pure patterns of order 2, with the relations ≤₁ and ≤₂.

**The two relations** hold between ordinals. They are defined together, by recursion on the larger ordinal.

- a ≤₁ b means: a ≤ b, and every finite set of ordinals below b has a *copy below a*. That is a strictly increasing map from the set to ordinals below a which leaves the elements below a where they are and preserves ≤₁ and ≤₂ [`R1_iff`].
- a ≤₂ b means: a ≤ b, and two conditions hold. First, every finite set of ordinals below b has a copy below a that also sends each element z ≥ a with z ≤₁ b to an ordinal z′ ≤₁ a. Second, let X be a finite set of ordinals below a, and P a list of relations that n points, in increasing order, shall have. If above each ordinal below a there is a finite set Y of ordinals below a such that X ∪ Y has n elements with these relations, then the same is true with b in place of a [`R2_iff`].

*Example.* If a ≤₁ b and a < b, then a ≥ ω; and ω ≤₁ ω+1, but not ω ≤₂ ω+1 *(checked in Lean, `Two.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`)*.

**Patterns and least copies.** A pattern is a finite linear order with two relations that have the simple properties of ≤₁ and ≤₂: both are reflexive and transitive, the second is contained in the first, and the first in the order; if x ≤ y ≤ z, then x ≤₁ z gives x ≤₁ y, and x ≤₂ z with y ≤₁ z gives x ≤₂ y [`Str.IsPattern`]. A *copy* in the ordinals is a strictly increasing map from its points to ordinals such that two points are related if and only if their values are, for both relations. A copy is *least* if no other copy has a smaller value at any point. So the pattern of two points x < y with x ≤₁ y has the least copy ω, ω+1; without the relation it has 0, 1.

Every such pattern has a least copy [`patterns_occur`]."""),
("This action has a rule on finite diagrams that does not mention ordinals [`rule_action`].",
"This action has a rule on finite diagrams that does not mention ordinals [`rule_action`]; it is written out below."),
("Infinitely many marks cannot be pairwise related by ≤₂,",
"""*The rule on finite diagrams for the second action.* A diagram consists of finite patterns in which no two different points are in the relation ≤₂: one, called *low*, and one, called the *block* of k, for each mark k; any of them can be empty [`Diag`]. From the diagram and finitely many marks one builds one pattern [`full`]. Its points are, in this order: the points of low; then for each mark k a point for the mark, followed by the points of its block; and two last points. A mark is ≤₁ all points after it. Two points of low, or of the same block, are related as there. The two last points are in both relations. No other two different points are related. The rule for a strictly increasing map h of the numbers makes the block of k the block of h(k), and gives every other mark the empty block [`Diag.map`]. In the least copy of the new pattern the old points have the values to which the action moves their old values [`rule_action`]. For the third action the same holds with two changes: low and the blocks can have pairs in ≤₂, but no chain of n+2 points; and at the end stands a chain of n+2 points in ≤₂ in place of the two last points [`Tower`, `pict`, `tower_rule`].

Infinitely many marks cannot be pairwise related by ≤₂,"""),
("and for the names added later `PageA.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`.",
"for the names added later `PageA.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`, and for the last ones `PageP.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`. The definitions of ≤₁, ≤₂ and patterns (`R1_iff`, `R2_iff`, `Str.IsPattern`) are in the library `Alexander313` of a neighbouring project, `Carlson/Semantics.lean` and beside it."),
]}
for p,prs in E.items():
    t=open(p).read(); n=len(t)
    for o,q in prs:
        assert t.count(o)==1,(p,t.count(o),o[:60]); t=t.replace(o,q)
    print(p,n,len(t),round(len(t)/n,3))
    if 'w' in sys.argv: open(p,'w').write(t)
